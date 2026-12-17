module

public import Defs
public import Common
public import Regularization
public import StrongQuotients
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# DisjointBlocks: Tensor Domains, Disjoint-Block Collapse Bound, Anchor Primality, and Field Intersection

Formalizes Sections 5.1 and 6.2 (preliminaries) of the paper:
- `isDomain_tensorProduct_isAlgClosed` (`Fact 6.3`): over an algebraically closed field `K`,
  the tensor product of two `K`-algebra integral domains is an integral domain (adapting
  `TauCeti.RingTheory.TensorProduct.IsDomain`).
- `disjoint_block_collapse_bound` (`Lemma 5.1`, AH20-compatible proof): if
  `Y₀ ⊕ X₁ ⊕ ... ⊕ X_m ⊆ R_{≤ d - 1}` is `regH B (vecLtDeg e d (2 * s₁))`-lifted strong over `U`
  and `f_r ∈ K[X̄_r]_d \ {0}` in `R / (Y₀)` with `m > 2 * s₁`, then `∑_r f_r` has no `s₁`-collapse
  in `R / (Y₀)` (proved via a `B`-hull of the collapse factors, specialization `w ↦ 0` into the
  literal polynomial ring `K[X̄]`, Leibniz + weighted Euler identity, Fact 6.3 prime chain, and
  Krull's height theorem `Ideal.height_le_card_of_mem_minimalPrimes_span_finset`).
- `weighted_dehomog_anchor_primality` (`Lemma 6.4(1)–(3)`): weighted dehomogenization and
  primality of `(H̃_s, H̃_{s'})` for disjoint-block anchors (using the elementary 6-line UFD
  `z₁`-nonzerodivisor proof).
- `disjoint_block_field_intersection` (`Lemma 6.5`): `⋂_{r=1}^m \overline{F_r}(X_r) = K` inside
  `AlgebraicClosure K` for pairwise disjoint nonempty finite variable blocks `X_1, ..., X_m`.
-/

@[expose] public section

namespace Depth4RankBound

open scoped TensorProduct

/-! ## 1. Fact 6.3: Tensor Product of Domains over an Algebraically Closed Field -/

/-- A nonzero element of a reduced finite-type algebra over an algebraically closed field `K`
is nonzero at some `K`-point (weak Nullstellensatz via Jacobson rings and Zariski's lemma). -/
private theorem exists_algHom_ne_zero_of_finiteType
    {K A : Type*} [Field K] [IsAlgClosed K] [CommRing A] [IsReduced A]
    [Algebra K A] [Algebra.FiniteType K A] {x : A} (hx : x ≠ 0) :
    ∃ φ : A →ₐ[K] K, φ x ≠ 0 := by
  have hnotnil : x ∉ (⊥ : Ideal A).radical := by
    intro h
    rw [Ideal.mem_radical_iff] at h
    rcases h with ⟨n, hn⟩
    rw [Ideal.mem_bot] at hn
    exact hx (IsReduced.eq_zero x ⟨n, hn⟩)
  obtain ⟨m, ⟨_, hm⟩, hxm⟩ := Ideal.eq_jacobson_iff_notMem.mp
    ((isJacobsonRing_of_finiteType (A := K)).out (Ideal.radical_isRadical (⊥ : Ideal A))) x hnotnil
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let ι : A ⧸ m →ₐ[K] K := IsAlgClosed.lift
  refine ⟨ι.comp (Ideal.Quotient.mkₐ K m), fun hx0 => hxm ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact ι.injective (by simpa using hx0)

/-- Coordinate functionals along a `K`-basis of `B` detect zero tensors in `A ⊗[K] B`. -/
private theorem exists_coord_rTensor_ne_zero
    {K A B : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {z : A ⊗[K] B} (hz : z ≠ 0) :
    ∃ ℓ : Module.Dual K B,
      ((TensorProduct.lid K A).toLinearMap ∘ₗ ℓ.rTensor A ∘ₗ (TensorProduct.comm K A B).toLinearMap) z ≠ 0 := by
  let b := Module.Free.chooseBasis K B
  by_contra! H
  apply hz
  let e : A ⊗[K] B ≃ₗ[K] (_ →₀ A ⊗[K] K) :=
    (TensorProduct.congr (LinearEquiv.refl K A) b.repr).trans
      (TensorProduct.finsuppRight K K A K _)
  apply e.injective
  rw [map_zero]
  ext i
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  apply (TensorProduct.rid K A).injective
  rw [map_zero]
  have heval : ∀ w : A ⊗[K] B,
      TensorProduct.rid K A (e w i) = ((TensorProduct.lid K A).toLinearMap ∘ₗ (b.coord i).rTensor A ∘ₗ
        (TensorProduct.comm K A B).toLinearMap) w := by
    intro w
    induction w with
    | tmul a v =>
      change TensorProduct.rid K A (TensorProduct.finsuppRight K K A K _ (a ⊗ₜ[K] b.repr v) i) =
        b.repr v i • a
      induction b.repr v using Finsupp.induction_linear with
      | zero => simp
      | add f g _ _ => simp [TensorProduct.tmul_add, map_add, add_smul]
      | single j r =>
        simp only [TensorProduct.finsuppRight_tmul_single, Finsupp.single_apply]
        split_ifs <;> simp
    | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
  rw [heval z]
  exact H (b.coord i)

/-- Over an algebraically closed field `K`, a finitely generated domain tensored with any domain
has no zero divisors. -/
private theorem eq_zero_or_eq_zero_of_mul_eq_zero_of_finiteType
    {K A B : Type*} [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [IsDomain B] [Algebra K B]
    {x y : A ⊗[K] B} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  let c (ℓ : Module.Dual K B) : A ⊗[K] B →ₗ[K] A :=
    (TensorProduct.lid K A).toLinearMap ∘ₗ ℓ.rTensor A ∘ₗ (TensorProduct.comm K A B).toLinearMap
  let Φ (φ : A →ₐ[K] K) : A ⊗[K] B →ₐ[K] B :=
    (Algebra.TensorProduct.lid K B).toAlgHom.comp (Algebra.TensorProduct.map φ (AlgHom.id K B))
  have hΦ (φ : A →ₐ[K] K) (ℓ : Module.Dual K B) (z : A ⊗[K] B) : ℓ (Φ φ z) = φ (c ℓ z) := by
    induction z with
    | tmul a b => simp [Φ, c, mul_comm]
    | add z w hz hw => simp only [map_add, hz, hw]
  by_contra! hxy
  obtain ⟨ℓ, hℓ⟩ := exists_coord_rTensor_ne_zero hxy.1
  obtain ⟨ℓ', hℓ'⟩ := exists_coord_rTensor_ne_zero hxy.2
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_finiteType (K := K) (mul_ne_zero hℓ hℓ')
  rw [map_mul φ] at hφ
  have hx : Φ φ x ≠ 0 := fun h0 => left_ne_zero_of_mul hφ (by rw [← hΦ, h0, map_zero])
  have hy : Φ φ y ≠ 0 := fun h0 => right_ne_zero_of_mul hφ (by rw [← hΦ, h0, map_zero])
  exact mul_ne_zero hx hy (by rw [← map_mul, h, map_zero])

/-- Universe-polymorphic version of Fact 6.3 for internal use. -/
private theorem isDomain_tensorProduct_isAlgClosed_univ
    (K : Type*) [Field K] [IsAlgClosed K]
    (E₁ E₂ : Type*) [CommRing E₁] [IsDomain E₁] [Algebra K E₁]
    [CommRing E₂] [IsDomain E₂] [Algebra K E₂] :
    IsDomain (E₁ ⊗[K] E₂) := by
  have : Nontrivial (E₁ ⊗[K] E₂) :=
    (Algebra.TensorProduct.includeLeft_injective (S := K) (algebraMap K E₂).injective).nontrivial
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} h => ?_⟩
  obtain ⟨M, hM, hxy⟩ :=
    TensorProduct.exists_finite_submodule_left_of_setFinite ({x, y} : Set (E₁ ⊗[K] E₂)) (Set.toFinite _)
  obtain ⟨s, rfl⟩ := Module.Finite.iff_fg.mp hM
  let A₀ := Algebra.adjoin K (s : Set E₁)
  have : Algebra.FiniteType K A₀ :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset s)
  have hle : Submodule.span K (s : Set E₁) ≤ Subalgebra.toSubmodule A₀ := Algebra.span_le_adjoin K _
  let ι : A₀ ⊗[K] E₂ →ₐ[K] E₁ ⊗[K] E₂ := Algebra.TensorProduct.map A₀.val (AlgHom.id K E₂)
  have hι : Function.Injective ι :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := E₂) A₀.val.toLinearMap
      Subtype.val_injective
  have hcomp (w : Submodule.span K (s : Set E₁) ⊗[K] E₂) :
      ι ((Submodule.inclusion hle).rTensor E₂ w) =
        (Submodule.span K (s : Set E₁)).subtype.rTensor E₂ w := by
    induction w with
    | tmul m b => simp [ι]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  have hrange (z : E₁ ⊗[K] E₂) (hz : z ∈ ({x, y} : Set (E₁ ⊗[K] E₂))) : ∃ z₀, ι z₀ = z := by
    obtain ⟨w, rfl⟩ := hxy hz
    exact ⟨_, hcomp w⟩
  obtain ⟨x₀, rfl⟩ := hrange x (by simp)
  obtain ⟨y₀, rfl⟩ := hrange y (by simp)
  rw [← map_mul, ← map_zero ι] at h
  rcases eq_zero_or_eq_zero_of_mul_eq_zero_of_finiteType (hι h) with h0 | h0
  · exact .inl (by rw [h0, map_zero])
  · exact .inr (by rw [h0, map_zero])

/-- **Fact 6.3**: Over an algebraically closed field `K`, the tensor product of two commutative
`K`-algebra integral domains is an integral domain. -/
theorem isDomain_tensorProduct_isAlgClosed
    (K : Type) [Field K] [IsAlgClosed K]
    (E₁ E₂ : Type) [CommRing E₁] [IsDomain E₁] [Algebra K E₁]
    [CommRing E₂] [IsDomain E₂] [Algebra K E₂] :
    IsDomain (E₁ ⊗[K] E₂) :=
  isDomain_tensorProduct_isAlgClosed_univ K E₁ E₂

/-! ## 3. Lemma 6.4(3): Pairwise Disjoint-Block Anchor Primality -/

/-- No monomial of weight `< d` appears in `Q * F` when `F` is weighted-homogeneous of weight `d`. -/
private lemma coeff_mul_eq_zero_of_isWeightedHomogeneous {σ K : Type*} [CommSemiring K]
    [DecidableEq σ] {w : σ → ℕ} {d : ℕ} {F Q : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w d) {e : σ →₀ ℕ} (he : Finsupp.weight w e < d) :
    (Q * F).coeff e = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  by_cases hFx : F.coeff x.2 = 0
  · simp [hFx]
  · exfalso
    have h1 : Finsupp.weight w x.2 = d := hF hFx
    have h2 : x.1 + x.2 = e := Finset.mem_antidiagonal.mp hx
    have h3 : Finsupp.weight w x.1 + Finsupp.weight w x.2 = Finsupp.weight w e := by
      rw [← map_add, h2]
    omega

/-- Evaluating `none ↦ 0` and `some v ↦ X v` has kernel exactly `(X none)`. -/
private lemma eval_z0_eq_zero_iff_dvd {τ K : Type*} [CommRing K]
    (P : MvPolynomial (Option τ) K) :
    MvPolynomial.aeval (Option.elim' (0 : MvPolynomial τ K) MvPolynomial.X) P = 0 ↔
      MvPolynomial.X none ∣ P := by
  let e : MvPolynomial (Option τ) K ≃ₐ[K] Polynomial (MvPolynomial τ K) :=
    MvPolynomial.optionEquivLeft K τ
  have hcomp : ∀ Q : MvPolynomial (Option τ) K,
      MvPolynomial.aeval (Option.elim' (0 : MvPolynomial τ K) MvPolynomial.X) Q =
        Polynomial.eval 0 (e Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [e]
    | add p q hp hq =>
      rw [map_add, map_add, Polynomial.eval_add, hp, hq]
    | mul_X p v hp =>
      rw [map_mul, map_mul, Polynomial.eval_mul, hp]
      cases v with
      | none => simp [e]
      | some t => simp [e]
  rw [hcomp P]
  constructor
  · intro h0
    have hdvd : Polynomial.X ∣ e P := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact h0
    rcases hdvd with ⟨q, hq⟩
    refine ⟨e.symm q, ?_⟩
    apply e.injective
    simp [e, hq]
  · rintro ⟨Q, rfl⟩
    simp [e]

/-- Variables of `MvPolynomial.aeval f p` are contained in the union of variables of `f v` for `v ∈ p.vars`. -/
private lemma vars_aeval_subset {σ τ K : Type*} [CommSemiring K] [DecidableEq σ] [DecidableEq τ]
    (f : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    (MvPolynomial.aeval f p).vars ⊆ p.vars.biUnion (fun v => (f v).vars) := by
  have h1 : MvPolynomial.aeval f p = MvPolynomial.bind₁ f p := rfl
  rw [h1]
  exact MvPolynomial.vars_bind₁ f p

/-- Two `aeval` homomorphisms agreeing on `p.vars` agree on `p`. -/
private lemma aeval_eq_of_eq_on_vars {σ K A : Type*} [CommSemiring K] [CommSemiring A]
    [Algebra K A] [DecidableEq σ] (f g : σ → A) (p : MvPolynomial σ K)
    (h : ∀ v ∈ p.vars, f v = g v) :
    MvPolynomial.aeval f p = MvPolynomial.aeval g p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
  congr 1
  rw [Finsupp.prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hv_mem : v ∈ p.vars := by
    rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
    exact ⟨e, MvPolynomial.mem_support_iff.mp he, hv⟩
  rw [map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X, h v hv_mem]

/-- In a polynomial ring over a domain, a divisor of a nonzero polynomial uses only variables
occurring in that polynomial. -/
private lemma vars_subset_of_dvd {σ K : Type*} [CommRing K] [IsDomain K] [DecidableEq σ]
    {g f : MvPolynomial σ K} (hf : f ≠ 0) (hdvd : g ∣ f) :
    g.vars ⊆ f.vars := by
  rcases hdvd with ⟨h, rfl⟩
  have hg : g ≠ 0 := left_ne_zero_of_mul hf
  have hh : h ≠ 0 := right_ne_zero_of_mul hf
  intro v hv
  let eqv : Option { x : σ // x ≠ v } ≃ σ := Equiv.optionSubtypeNe v
  let e : MvPolynomial σ K ≃ₐ[K] Polynomial (MvPolynomial { x : σ // x ≠ v } K) :=
    (MvPolynomial.renameEquiv K eqv.symm).trans (MvPolynomial.optionEquivLeft K _)
  have he_nz : ∀ p : MvPolynomial σ K, p ≠ 0 → e p ≠ 0 := fun p hp h0 => hp (e.injective (by simpa using h0))
  have hdeg_zero : ∀ p : MvPolynomial σ K, v ∉ p.vars → (e p).natDegree = 0 := by
    intro p hp
    have hconst : ∃ c, e p = Polynomial.C c := by
      rw [p.as_sum, map_sum]
      have hterm : ∀ m ∈ p.support, ∃ c, e (MvPolynomial.monomial m (p.coeff m)) = Polynomial.C c := by
        intro m hm
        have hmv : m v = 0 := by
          by_contra hne
          apply hp
          rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
          exact ⟨m, MvPolynomial.mem_support_iff.mp hm, Finsupp.mem_support_iff.mpr hne⟩
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
        have hprod : ∀ x ∈ m.support, ∃ c, e (MvPolynomial.X x ^ m x) = Polynomial.C c := by
          intro x hx
          have hxv : x ≠ v := fun hxv => (Finsupp.mem_support_iff.mp hx) (hxv ▸ hmv)
          have hsymm : eqv.symm x = some ⟨x, hxv⟩ := by
            apply eqv.injective
            simp [eqv, hxv]
          refine ⟨(MvPolynomial.X ⟨x, hxv⟩) ^ m x, ?_⟩
          simp [e, hsymm]
        choose c hc using hprod
        refine ⟨MvPolynomial.C (p.coeff m) * ∏ x ∈ m.support.attach, c x.1 x.2, ?_⟩
        rw [map_mul, map_prod]
        congr 1
        · simp [e]
        · rw [← Finset.prod_attach m.support]
          exact Finset.prod_congr rfl fun x _ => hc x.1 x.2
      choose c hc using hterm
      refine ⟨∑ m ∈ p.support.attach, c m.1 m.2, ?_⟩
      rw [map_sum, ← Finset.sum_attach p.support]
      exact Finset.sum_congr rfl fun m _ => hc m.1 m.2
    rcases hconst with ⟨c, hc⟩
    rw [hc, Polynomial.natDegree_C]
  have hdeg_pos : 0 < (e g).natDegree := by
    by_contra h0
    have hnd : (e g).natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hC : e g = Polynomial.C ((e g).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnd
    have hren_C : ∀ q : MvPolynomial { x : σ // x ≠ v } K,
        e (MvPolynomial.rename Subtype.val q) = Polynomial.C q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp [e]
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | mul_X p₁ x h₁ =>
        rw [map_mul, map_mul, map_mul, h₁]
        congr 1
        have hsymm : eqv.symm x.1 = some x := by
          apply eqv.injective
          simp [eqv, x.2]
        simp [e, hsymm]
    have hg_eq : g = MvPolynomial.rename Subtype.val ((e g).coeff 0) :=
      e.injective (hC.trans (hren_C _).symm)
    rw [hg_eq] at hv
    have hsub := MvPolynomial.vars_rename (f := (Subtype.val : { x : σ // x ≠ v } → σ)) ((e g).coeff 0) hv
    rw [Finset.mem_image] at hsub
    rcases hsub with ⟨x, _, hxv⟩
    exact x.2 hxv
  by_contra hnot
  have h0 := hdeg_zero (g * h) hnot
  rw [map_mul, Polynomial.natDegree_mul (he_nz g hg) (he_nz h hh)] at h0
  omega

/-- Two nonzero polynomials in disjoint variable sets over a field are relatively prime. -/
private lemma isRelPrime_of_disjoint_vars {σ K : Type*} [Field K] [DecidableEq σ]
    {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hdisj : Disjoint f.vars g.vars) : IsRelPrime f g := by
  intro d hdf hdg
  have hd0 : d ≠ 0 := fun h0 => hf (by rw [h0] at hdf; exact zero_dvd_iff.mp hdf)
  have hvars : d.vars = ∅ := by
    ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    exact Finset.disjoint_left.mp hdisj (vars_subset_of_dvd hf hdf hv) (vars_subset_of_dvd hg hdg hv)
  have hC : d = MvPolynomial.C (d.coeff 0) := MvPolynomial.vars_eq_empty_iff_eq_C.mp hvars
  have hc0 : d.coeff 0 ≠ 0 := fun h0 => hd0 (by rw [hC, h0, map_zero])
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

/-- `MvPolynomial.X none` is prime in `MvPolynomial (Option τ) K` over a field `K`. -/
private lemma prime_X_none {τ K : Type*} [Field K] :
    Prime (MvPolynomial.X (none : Option τ) : MvPolynomial (Option τ) K) := by
  let e : MvPolynomial (Option τ) K ≃ₐ[K] Polynomial (MvPolynomial τ K) :=
    MvPolynomial.optionEquivLeft K τ
  have hX : e (MvPolynomial.X none) = Polynomial.X := by simp [e]
  have hP : Prime (Polynomial.X : Polynomial (MvPolynomial τ K)) := Polynomial.prime_X
  rw [← hX] at hP
  exact (MulEquiv.prime_iff e.toMulEquiv).mp hP

/-- Helper for Lemma 6.4(3): `X none` is a non-zerodivisor on `A / (H s, H s')`. -/
private lemma anchor_z_nzd {K : Type} [Field K] {β : ℕ} (sz : Fin β → ℕ)
    (H : Fin β → MvPolynomial (Option (Σ r : Fin β, Fin (sz r))) K)
    (hH_nz : ∀ r, ¬ MvPolynomial.X none ∣ H r)
    (hH_vars : ∀ r v, v ∈ (H r).vars → v = none ∨ ∃ j, v = some ⟨r, j⟩)
    {s s' : Fin β} (hss' : s ≠ s')
    (Q : MvPolynomial (Option (Σ r : Fin β, Fin (sz r))) K)
    (hQ : MvPolynomial.X none * Q ∈ Ideal.span ({H s, H s'} : Set _)) :
    Q ∈ Ideal.span ({H s, H s'} : Set _) := by
  classical
  let τ_t := Σ r : Fin β, Fin (sz r)
  let σ_t := Option τ_t
  let A_t := MvPolynomial σ_t K
  let B_t := MvPolynomial τ_t K
  let z : A_t := MvPolynomial.X none
  rw [Ideal.mem_span_pair] at hQ ⊢
  rcases hQ with ⟨A₁, A₂, hEq⟩
  let eval_z0 : A_t →ₐ[K] B_t := MvPolynomial.aeval (Option.elim' (0 : B_t) MvPolynomial.X)
  have h0 : eval_z0 A₁ * eval_z0 (H s) + eval_z0 A₂ * eval_z0 (H s') = 0 := by
    have h1 := congrArg eval_z0 hEq
    have hz0 : eval_z0 z = 0 := by
      change MvPolynomial.aeval (Option.elim' (0 : B_t) MvPolynomial.X) (MvPolynomial.X none) = 0
      rw [MvPolynomial.aeval_X]; rfl
    rw [map_add, map_mul, map_mul, map_mul, hz0, zero_mul] at h1
    exact h1
  have hHs0 : eval_z0 (H s) ≠ 0 := fun h => hH_nz s ((eval_z0_eq_zero_iff_dvd (H s)).mp h)
  have hHs'0 : eval_z0 (H s') ≠ 0 := fun h => hH_nz s' ((eval_z0_eq_zero_iff_dvd (H s')).mp h)
  have hvars_z0 : ∀ r (t : τ_t), t ∈ (eval_z0 (H r)).vars → t.1 = r := by
    intro r t ht
    have hsub := vars_aeval_subset (Option.elim' (0 : B_t) MvPolynomial.X) (H r) ht
    rw [Finset.mem_biUnion] at hsub
    rcases hsub with ⟨v, hv, htv⟩
    rcases hH_vars r v hv with rfl | ⟨j, rfl⟩
    · simp at htv
    · simp only [Option.elim'_some, MvPolynomial.vars_X, Finset.mem_singleton] at htv
      subst htv; rfl
  have hdisj : Disjoint (eval_z0 (H s')).vars (eval_z0 (H s)).vars := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    exact hss' ((hvars_z0 s t ht2).symm.trans (hvars_z0 s' t ht1))
  have hrel : IsRelPrime (eval_z0 (H s')) (eval_z0 (H s)) :=
    isRelPrime_of_disjoint_vars hHs'0 hHs0 hdisj
  have hdvd_mul : eval_z0 (H s') ∣ eval_z0 A₁ * eval_z0 (H s) :=
    ⟨-eval_z0 A₂, by linear_combination h0⟩
  let : NormalizationMonoid B_t :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := B_t)).toNormalizationMonoid
  let : NormalizedGCDMonoid B_t := UniqueFactorizationMonoid.toNormalizedGCDMonoid B_t
  rcases hrel.dvd_of_dvd_mul_right hdvd_mul with ⟨C₀, hC₀⟩
  let embed : B_t →ₐ[K] A_t := MvPolynomial.rename Option.some
  have heval_embed : ∀ p : B_t, eval_z0 (embed p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      change MvPolynomial.aeval _ (MvPolynomial.rename Option.some (MvPolynomial.C c)) = MvPolynomial.C c
      rw [MvPolynomial.rename_C, MvPolynomial.aeval_C]; rfl
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p t hp =>
      rw [map_mul, map_mul, hp]
      congr 1
      change MvPolynomial.aeval _ (MvPolynomial.rename Option.some (MvPolynomial.X t)) = MvPolynomial.X t
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]; rfl
  let C : A_t := embed C₀
  have hA1_diff : eval_z0 (A₁ - C * H s') = 0 := by
    simp [map_sub, map_mul, C, heval_embed, hC₀, mul_comm]
  rcases (eval_z0_eq_zero_iff_dvd (A₁ - C * H s')).mp hA1_diff with ⟨B₁, hB₁⟩
  have hA1_eq : A₁ = C * H s' + z * B₁ := by linear_combination hB₁
  have hstep : z * (Q - B₁ * H s) = (C * H s + A₂) * H s' := by
    linear_combination -hEq + hA1_eq * H s
  have hz_dvd_left : z ∣ C * H s + A₂ :=
    (prime_X_none.dvd_or_dvd ⟨Q - B₁ * H s, hstep.symm⟩).resolve_right (hH_nz s')
  rcases hz_dvd_left with ⟨B₂, hB₂⟩
  have hQ_eq : Q = B₁ * H s + B₂ * H s' := by
    have hz0 : z ≠ 0 := MvPolynomial.X_ne_zero none
    have hmul : z * (Q - B₁ * H s) = z * (B₂ * H s') := by
      calc z * (Q - B₁ * H s) = (C * H s + A₂) * H s' := hstep
        _ = z * B₂ * H s' := by rw [hB₂]
        _ = z * (B₂ * H s') := by ring
    have hcancel := mul_left_cancel₀ hz0 hmul
    linear_combination hcancel
  exact ⟨B₁, B₂, hQ_eq.symm⟩

/-- Helper alias ensuring `TensorProduct` uses `Semiring.toAddCommMonoid` and `Algebra.toModule`
for nested algebra tensor products (avoiding instance diamonds with `Localization`). -/
private abbrev AlgTensor (K A B : Type*) [CommSemiring K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] : Type _ := A ⊗[K] B

set_option maxHeartbeats 400000 in
/-- Helper for Lemma 6.4(3): two prime generators in disjoint variable blocks generate a prime
ideal in `Localization.Away (X none)`. -/
private lemma isPrime_span_two_disjoint_away {K : Type} [Field K] [IsAlgClosed K]
    {β : ℕ} (sz : Fin β → ℕ) {s s' : Fin β} (hss' : s ≠ s')
    (h_s : MvPolynomial (Fin (sz s)) K) (h_s' : MvPolynomial (Fin (sz s')) K)
    (h_s_prime : (Ideal.span ({h_s} : Set (MvPolynomial (Fin (sz s)) K))).IsPrime)
    (h_s'_prime : (Ideal.span ({h_s'} : Set (MvPolynomial (Fin (sz s')) K))).IsPrime) :
    let τ_t := Σ r : Fin β, Fin (sz r)
    let σ_t := Option τ_t
    let z : MvPolynomial σ_t K := MvPolynomial.X none
    let ι : MvPolynomial σ_t K →ₐ[K] Localization.Away z := IsScalarTower.toAlgHom K _ _
    (Ideal.span ({ι (MvPolynomial.rename (fun j => some ⟨s, j⟩) h_s),
                  ι (MvPolynomial.rename (fun j => some ⟨s', j⟩) h_s')} :
      Set (Localization.Away z))).IsPrime := by
  classical
  intro τ_t σ_t z ι
  let Ds_t := MvPolynomial (Fin (sz s)) K ⧸ Ideal.span ({h_s} : Set _)
  let Ds'_t := MvPolynomial (Fin (sz s')) K ⧸ Ideal.span ({h_s'} : Set _)
  let τ_rest_t := { t : τ_t // t.1 ≠ s ∧ t.1 ≠ s' }
  let A_rest_t := MvPolynomial (Option τ_rest_t) K
  let z_rest : A_rest_t := MvPolynomial.X none
  let D_rest_t := Localization.Away z_rest
  have : (Ideal.span ({h_s} : Set (MvPolynomial (Fin (sz s)) K))).IsPrime := h_s_prime
  have : (Ideal.span ({h_s'} : Set (MvPolynomial (Fin (sz s')) K))).IsPrime := h_s'_prime
  have : IsDomain Ds_t := Ideal.Quotient.isDomain _
  have : IsDomain Ds'_t := Ideal.Quotient.isDomain _
  have : IsDomain D_rest_t := IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers z_rest) (S := D_rest_t)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero none)))
  let D12 := AlgTensor K Ds_t Ds'_t
  let D123 := AlgTensor K D12 D_rest_t
  have : IsDomain D12 := isDomain_tensorProduct_isAlgClosed_univ K Ds_t Ds'_t
  have hD123 : IsDomain D123 := isDomain_tensorProduct_isAlgClosed_univ K D12 D_rest_t
  let mk_s : MvPolynomial (Fin (sz s)) K →ₐ[K] Ds_t := Ideal.Quotient.mkₐ K _
  let mk_s' : MvPolynomial (Fin (sz s')) K →ₐ[K] Ds'_t := Ideal.Quotient.mkₐ K _
  let ι_rest : A_rest_t →ₐ[K] D_rest_t := IsScalarTower.toAlgHom K A_rest_t D_rest_t
  have hz_unit : IsUnit (ι z) := IsLocalization.Away.algebraMap_isUnit z
  let θ_A : MvPolynomial σ_t K →ₐ[K] D123 :=
    MvPolynomial.aeval fun v : σ_t =>
      match v with
      | none => ((1 : Ds_t) ⊗ₜ[K] (1 : Ds'_t)) ⊗ₜ[K] (ι_rest z_rest)
      | some t =>
        if h1 : t.1 = s then (mk_s (MvPolynomial.X (h1 ▸ t.2)) ⊗ₜ[K] (1 : Ds'_t)) ⊗ₜ[K] (1 : D_rest_t)
        else if h2 : t.1 = s' then ((1 : Ds_t) ⊗ₜ[K] mk_s' (MvPolynomial.X (h2 ▸ t.2))) ⊗ₜ[K] (1 : D_rest_t)
        else ((1 : Ds_t) ⊗ₜ[K] (1 : Ds'_t)) ⊗ₜ[K] (ι_rest (MvPolynomial.X (some ⟨t, h1, h2⟩)))
  have hθ_z_unit : IsUnit (θ_A z) := by
    have hu : IsUnit (ι_rest z_rest) := IsLocalization.Away.algebraMap_isUnit z_rest
    have : θ_A z = Algebra.TensorProduct.includeRight (ι_rest z_rest) := by
      change MvPolynomial.aeval _ (MvPolynomial.X none) = _
      rw [MvPolynomial.aeval_X]
      rfl
    rw [this]
    exact hu.map Algebra.TensorProduct.includeRight
  let Θ : Localization.Away z →ₐ[K] D123 :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away z) z (f := θ_A) hθ_z_unit
  let J : Ideal (Localization.Away z) :=
    Ideal.span ({ι (MvPolynomial.rename (fun j => some ⟨s, j⟩) h_s),
                 ι (MvPolynomial.rename (fun j => some ⟨s', j⟩) h_s')} : Set _)
  let mkJ : Localization.Away z →ₐ[K] Localization.Away z ⧸ J := Ideal.Quotient.mkₐ K J
  let f_s : Ds_t →ₐ[K] Localization.Away z ⧸ J :=
    Ideal.Quotient.liftₐ _ (mkJ.comp (ι.comp (MvPolynomial.rename (fun j => (some ⟨s, j⟩ : σ_t)))))
      (by
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        simp only [AlgHom.comp_apply, map_mul]
        have h0 : mkJ (ι (MvPolynomial.rename (fun j => (some ⟨s, j⟩ : σ_t)) h_s)) = 0 := by
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Set.mem_insert _ _)
        rw [h0, zero_mul])
  let f_s' : Ds'_t →ₐ[K] Localization.Away z ⧸ J :=
    Ideal.Quotient.liftₐ _ (mkJ.comp (ι.comp (MvPolynomial.rename (fun j => (some ⟨s', j⟩ : σ_t)))))
      (by
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        simp only [AlgHom.comp_apply, map_mul]
        have h0 : mkJ (ι (MvPolynomial.rename (fun j => (some ⟨s', j⟩ : σ_t)) h_s')) = 0 := by
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rw [h0, zero_mul])
  let f_rest_A : A_rest_t →ₐ[K] Localization.Away z ⧸ J :=
    mkJ.comp (ι.comp (MvPolynomial.rename fun v : Option τ_rest_t =>
      match v with
      | none => none
      | some t => some t.1))
  have hf_rest_unit : IsUnit (f_rest_A z_rest) := by
    have h1 : f_rest_A z_rest = mkJ (ι z) := by
      simp only [f_rest_A, AlgHom.comp_apply, z, z_rest]
      rw [MvPolynomial.rename_X]
    rw [h1]
    exact hz_unit.map mkJ
  let f_rest : D_rest_t →ₐ[K] Localization.Away z ⧸ J :=
    IsLocalization.Away.liftAlgHom (S := D_rest_t) z_rest (f := f_rest_A) hf_rest_unit
  let f_ss' : D12 →ₐ[K] Localization.Away z ⧸ J :=
    Algebra.TensorProduct.lift f_s f_s' (fun _ _ => Commute.all _ _)
  let Θ_inv : D123 →ₐ[K] Localization.Away z ⧸ J :=
    Algebra.TensorProduct.lift f_ss' f_rest (fun _ _ => Commute.all _ _)
  have hΘ_inv_Θ : Θ_inv.comp Θ = mkJ := by
    apply IsLocalization.algHom_ext (Submonoid.powers z)
    apply MvPolynomial.algHom_ext
    intro v
    change Θ_inv (Θ (ι (MvPolynomial.X v))) = mkJ (ι (MvPolynomial.X v))
    have hΘ_ι : Θ (ι (MvPolynomial.X v)) = θ_A (MvPolynomial.X v) :=
      IsLocalization.Away.lift_eq (S := Localization.Away z) z (g := θ_A.toRingHom) hθ_z_unit _
    rw [hΘ_ι]
    cases v with
    | none =>
      have h1 : θ_A (MvPolynomial.X none) = ((1 : Ds_t) ⊗ₜ[K] (1 : Ds'_t)) ⊗ₜ[K] (ι_rest z_rest) :=
        MvPolynomial.aeval_X _ none
      rw [h1]
      dsimp only [Θ_inv]
      erw [Algebra.TensorProduct.lift_tmul]
      dsimp only [f_ss']
      erw [Algebra.TensorProduct.lift_tmul]
      rw [map_one, map_one, one_mul, one_mul]
      have hf : f_rest (ι_rest z_rest) = f_rest_A z_rest :=
        IsLocalization.Away.lift_eq (S := D_rest_t) z_rest (g := f_rest_A.toRingHom) hf_rest_unit _
      rw [hf]
      simp only [f_rest_A, AlgHom.comp_apply, z, z_rest]
      rw [MvPolynomial.rename_X]
    | some t =>
      have h1 : θ_A (MvPolynomial.X (some t)) =
          if h1 : t.1 = s then (mk_s (MvPolynomial.X (h1 ▸ t.2)) ⊗ₜ[K] (1 : Ds'_t)) ⊗ₜ[K] (1 : D_rest_t)
          else if h2 : t.1 = s' then ((1 : Ds_t) ⊗ₜ[K] mk_s' (MvPolynomial.X (h2 ▸ t.2))) ⊗ₜ[K] (1 : D_rest_t)
          else ((1 : Ds_t) ⊗ₜ[K] (1 : Ds'_t)) ⊗ₜ[K] (ι_rest (MvPolynomial.X (some ⟨t, h1, h2⟩))) :=
        MvPolynomial.aeval_X _ (some t)
      rw [h1]
      split_ifs with h1' h2'
      · subst h1'
        dsimp only [Θ_inv]
        erw [Algebra.TensorProduct.lift_tmul]
        rw [map_one, mul_one]
        dsimp only [f_ss']
        erw [Algebra.TensorProduct.lift_tmul]
        rw [map_one, mul_one]
        change (mkJ.comp (ι.comp (MvPolynomial.rename (fun j => (some ⟨t.1, j⟩ : σ_t))))) (MvPolynomial.X t.2) = _
        simp only [AlgHom.comp_apply]
        rw [MvPolynomial.rename_X]
      · subst h2'
        dsimp only [Θ_inv]
        erw [Algebra.TensorProduct.lift_tmul]
        rw [map_one, mul_one]
        dsimp only [f_ss']
        erw [Algebra.TensorProduct.lift_tmul]
        rw [map_one, one_mul]
        change (mkJ.comp (ι.comp (MvPolynomial.rename (fun j => (some ⟨t.1, j⟩ : σ_t))))) (MvPolynomial.X t.2) = _
        simp only [AlgHom.comp_apply]
        rw [MvPolynomial.rename_X]
      · dsimp only [Θ_inv]
        erw [Algebra.TensorProduct.lift_tmul]
        dsimp only [f_ss']
        erw [Algebra.TensorProduct.lift_tmul]
        rw [map_one, map_one, one_mul, one_mul]
        have hf : f_rest (ι_rest (MvPolynomial.X (some ⟨t, h1', h2'⟩))) =
            f_rest_A (MvPolynomial.X (some ⟨t, h1', h2'⟩)) :=
          IsLocalization.Away.lift_eq (S := D_rest_t) z_rest (g := f_rest_A.toRingHom) hf_rest_unit _
        rw [hf]
        simp only [f_rest_A, AlgHom.comp_apply]
        rw [MvPolynomial.rename_X]
  have hJ_ker : J = RingHom.ker Θ.toRingHom := by
    ext x
    rw [RingHom.mem_ker]
    constructor
    · intro hx
      have hle : J ≤ RingHom.ker Θ.toRingHom := by
        rw [Ideal.span_le]
        rintro _ (rfl | rfl)
        · change Θ (ι (MvPolynomial.rename (fun j => some ⟨s, j⟩) h_s)) = 0
          have h1 : ∀ p : MvPolynomial (Fin (sz s)) K,
              Θ (ι (MvPolynomial.rename (fun j => (some ⟨s, j⟩ : σ_t)) p)) =
                (mk_s p ⊗ₜ[K] (1 : Ds'_t)) ⊗ₜ[K] (1 : D_rest_t) := by
            intro p
            induction p using MvPolynomial.induction_on with
            | C c =>
              change Θ (ι (MvPolynomial.rename _ (algebraMap K _ c))) =
                (mk_s (algebraMap K _ c) ⊗ₜ[K] (1 : Ds'_t)) ⊗ₜ[K] (1 : D_rest_t)
              rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
                Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
              change c • (((1 : Ds_t) ⊗ₜ[K] (1 : Ds'_t)) ⊗ₜ[K] (1 : D_rest_t)) = _
              rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
            | add p q hp hq =>
              rw [map_add, map_add, map_add, map_add, hp, hq, TensorProduct.add_tmul,
                TensorProduct.add_tmul]
            | mul_X p j hp =>
              rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.rename_X]
              have hX : Θ (ι (MvPolynomial.X (some ⟨s, j⟩))) = θ_A (MvPolynomial.X (some ⟨s, j⟩)) :=
                IsLocalization.Away.lift_eq (S := Localization.Away z) z (g := θ_A.toRingHom) hθ_z_unit _
              rw [hX]
              have hX' : θ_A (MvPolynomial.X (some ⟨s, j⟩)) =
                  (mk_s (MvPolynomial.X j) ⊗ₜ[K] (1 : Ds'_t)) ⊗ₜ[K] (1 : D_rest_t) := by
                dsimp only [θ_A]
                rw [MvPolynomial.aeval_X]
                simp only [dite_true]
              rw [hX']
              have hmul1 : ∀ (a₁ a₂ : D12) (b₁ b₂ : D_rest_t),
                  ((a₁ ⊗ₜ[K] b₁ : D123) * (a₂ ⊗ₜ[K] b₂ : D123)) = (a₁ * a₂) ⊗ₜ[K] (b₁ * b₂) :=
                fun a₁ a₂ b₁ b₂ => Algebra.TensorProduct.tmul_mul_tmul a₁ a₂ b₁ b₂
              have hmul2 : ∀ (a₁ a₂ : Ds_t) (b₁ b₂ : Ds'_t),
                  ((a₁ ⊗ₜ[K] b₁ : D12) * (a₂ ⊗ₜ[K] b₂ : D12)) = (a₁ * a₂) ⊗ₜ[K] (b₁ * b₂) :=
                fun a₁ a₂ b₁ b₂ => Algebra.TensorProduct.tmul_mul_tmul a₁ a₂ b₁ b₂
              rw [hmul1, hmul2, ← map_mul, mul_one, mul_one]
          rw [h1 h_s]
          have h0 : mk_s h_s = 0 := by
            rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span (Set.mem_singleton h_s)
          simp [h0]
        · change Θ (ι (MvPolynomial.rename (fun j => some ⟨s', j⟩) h_s')) = 0
          have h1 : ∀ p : MvPolynomial (Fin (sz s')) K,
              Θ (ι (MvPolynomial.rename (fun j => (some ⟨s', j⟩ : σ_t)) p)) =
                ((1 : Ds_t) ⊗ₜ[K] mk_s' p) ⊗ₜ[K] (1 : D_rest_t) := by
            intro p
            induction p using MvPolynomial.induction_on with
            | C c =>
              change Θ (ι (MvPolynomial.rename _ (algebraMap K _ c))) =
                ((1 : Ds_t) ⊗ₜ[K] mk_s' (algebraMap K _ c)) ⊗ₜ[K] (1 : D_rest_t)
              rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
                Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
              change c • (((1 : Ds_t) ⊗ₜ[K] (1 : Ds'_t)) ⊗ₜ[K] (1 : D_rest_t)) = _
              rw [TensorProduct.smul_tmul']
              congr 1
              rw [TensorProduct.tmul_smul]
            | add p q hp hq =>
              rw [map_add, map_add, map_add, map_add, hp, hq, TensorProduct.tmul_add,
                TensorProduct.add_tmul]
            | mul_X p j hp =>
              rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.rename_X]
              have hX : Θ (ι (MvPolynomial.X (some ⟨s', j⟩))) = θ_A (MvPolynomial.X (some ⟨s', j⟩)) :=
                IsLocalization.Away.lift_eq (S := Localization.Away z) z (g := θ_A.toRingHom) hθ_z_unit _
              rw [hX]
              have hX' : θ_A (MvPolynomial.X (some ⟨s', j⟩)) =
                  ((1 : Ds_t) ⊗ₜ[K] mk_s' (MvPolynomial.X j)) ⊗ₜ[K] (1 : D_rest_t) := by
                dsimp only [θ_A]
                rw [MvPolynomial.aeval_X]
                simp only [hss'.symm, dite_false, dite_true]
              rw [hX']
              have hmul1 : ∀ (a₁ a₂ : D12) (b₁ b₂ : D_rest_t),
                  ((a₁ ⊗ₜ[K] b₁ : D123) * (a₂ ⊗ₜ[K] b₂ : D123)) = (a₁ * a₂) ⊗ₜ[K] (b₁ * b₂) :=
                fun a₁ a₂ b₁ b₂ => Algebra.TensorProduct.tmul_mul_tmul a₁ a₂ b₁ b₂
              have hmul2 : ∀ (a₁ a₂ : Ds_t) (b₁ b₂ : Ds'_t),
                  ((a₁ ⊗ₜ[K] b₁ : D12) * (a₂ ⊗ₜ[K] b₂ : D12)) = (a₁ * a₂) ⊗ₜ[K] (b₁ * b₂) :=
                fun a₁ a₂ b₁ b₂ => Algebra.TensorProduct.tmul_mul_tmul a₁ a₂ b₁ b₂
              rw [hmul1, hmul2, ← map_mul, mul_one, mul_one]
          rw [h1 h_s']
          have h0 : mk_s' h_s' = 0 := by
            rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span (Set.mem_singleton h_s')
          simp [h0]
      exact hle hx
    · intro hx
      have h0 : mkJ x = 0 := by
        rw [← hΘ_inv_Θ]
        change Θ_inv (Θ x) = 0
        change Θ x = 0 at hx
        rw [hx, map_zero]
      rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
  change J.IsPrime
  rw [hJ_ker]
  have : IsDomain D123 := hD123
  refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
  · have h1 : Θ 1 = 0 := (Ideal.eq_top_iff_one _).mp htop
    rw [map_one] at h1
    rcases hD123.exists_pair_ne with ⟨x, y, hxy⟩
    exact hxy (by rw [← mul_one x, h1, mul_zero, ← mul_one y, h1, mul_zero])
  · simp only [RingHom.mem_ker, map_mul] at hab ⊢
    exact mul_eq_zero.mp hab

/-- **Lemma 6.4(3) (Pairwise Disjoint-Block Anchor Primality)**: In a weighted polynomial ring
`K[z₁, X̃₁, ..., X̃_β]` (represented as `MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K` with
`none` for `z₁`), if `H̃_s` (`s : Fin β`) are weighted-homogeneous irreducibles of weight `d ≥ 2`
using only `z₁` and block `s` with `z₁ ∤ H̃_s`, then for `s ≠ s'`, `(H̃_s, H̃_{s'})` is a prime ideal
containing no nonzero weighted-homogeneous polynomial of weight `< d`. -/
theorem disjoint_anchor_ideal_prime {K : Type} [Field K] [IsAlgClosed K]
    {β d : ℕ} (hd : 2 ≤ d) (sz : Fin β → ℕ)
    (w : Option (Σ s : Fin β, Fin (sz s)) → ℕ)
    (hw_z : w none = 1) (hw_pos : ∀ v, 1 ≤ w v ∧ w v < d)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hH_hom : ∀ s, (H s).IsWeightedHomogeneous w d)
    (hH_irred : ∀ s, Irreducible (H s))
    (hH_nz : ∀ s, ¬ MvPolynomial.X none ∣ H s)
    (hH_vars : ∀ s v, v ∈ (H s).vars → v = none ∨ ∃ j, v = some ⟨s, j⟩)
    {s s' : Fin β} (hss' : s ≠ s') :
    (Ideal.span ({H s, H s'} : Set _)).IsPrime ∧
    (∀ P : MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K, ∀ m < d,
      P.IsWeightedHomogeneous w m → P ∈ Ideal.span ({H s, H s'} : Set _) → P = 0) := by
  classical
  let τ_t := Σ r : Fin β, Fin (sz r)
  let σ_t := Option τ_t
  let A_t := MvPolynomial σ_t K
  let B_t := MvPolynomial τ_t K
  let z : A_t := MvPolynomial.X none
  let I : Ideal A_t := Ideal.span ({H s, H s'} : Set A_t)
  -- Part 2: No nonzero weighted-homogeneous polynomial of weight `< d` lies in `I`.
  have hPart2 : ∀ P : A_t, ∀ m < d, P.IsWeightedHomogeneous w m → P ∈ I → P = 0 := by
    intro P m hm hP hPI
    rw [Ideal.mem_span_pair] at hPI
    rcases hPI with ⟨A₁, A₂, hEq⟩
    ext e
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hne
    have hwe : Finsupp.weight w e = m := hP hne
    have hlt : Finsupp.weight w e < d := hwe ▸ hm
    have h1 := coeff_mul_eq_zero_of_isWeightedHomogeneous (hH_hom s) (Q := A₁) hlt
    have h2 := coeff_mul_eq_zero_of_isWeightedHomogeneous (hH_hom s') (Q := A₂) hlt
    have hadd : (A₁ * H s + A₂ * H s').coeff e = (A₁ * H s).coeff e + (A₂ * H s').coeff e :=
      map_add (MvPolynomial.lcoeff K e) (A₁ * H s) (A₂ * H s')
    rw [← hEq, hadd, h1, h2, add_zero] at hne
    exact hne rfl
  refine ⟨?_, hPart2⟩
  -- Part 1: `I` is prime via weighted dehomogenization in `Localization.Away z`.
  let Az_t := Localization.Away z
  let ι : A_t →ₐ[K] Az_t := IsScalarTower.toAlgHom K A_t Az_t
  have hz_unit : IsUnit (ι z) := IsLocalization.Away.algebraMap_isUnit z
  let z_inv : Az_t := ↑(hz_unit.unit⁻¹)
  have hz_inv_mul : ι z * z_inv = 1 := hz_unit.mul_val_inv
  have hz_mul_inv : z_inv * ι z = 1 := hz_unit.val_inv_mul
  let φ_fwd : A_t →ₐ[K] Az_t := MvPolynomial.aeval fun v : σ_t =>
    match v with
    | none => ι z
    | some t => ι (MvPolynomial.X (some t)) * (ι z) ^ (w (some t))
  let φ_bwd : A_t →ₐ[K] Az_t := MvPolynomial.aeval fun v : σ_t =>
    match v with
    | none => ι z
    | some t => ι (MvPolynomial.X (some t)) * z_inv ^ (w (some t))
  have hφ_fwd_z : φ_fwd z = ι z := MvPolynomial.aeval_X _ none
  have hφ_bwd_z : φ_bwd z = ι z := MvPolynomial.aeval_X _ none
  let Ψ_fwd : Az_t →ₐ[K] Az_t :=
    IsLocalization.Away.liftAlgHom (S := Az_t) z (f := φ_fwd) (hφ_fwd_z.symm ▸ hz_unit)
  let Ψ_bwd : Az_t →ₐ[K] Az_t :=
    IsLocalization.Away.liftAlgHom (S := Az_t) z (f := φ_bwd) (hφ_bwd_z.symm ▸ hz_unit)
  have hΨ_fwd_ι : ∀ a : A_t, Ψ_fwd (ι a) = φ_fwd a := fun a =>
    IsLocalization.Away.lift_eq (S := Az_t) z (g := φ_fwd.toRingHom) (hφ_fwd_z.symm ▸ hz_unit) a
  have hΨ_bwd_ι : ∀ a : A_t, Ψ_bwd (ι a) = φ_bwd a := fun a =>
    IsLocalization.Away.lift_eq (S := Az_t) z (g := φ_bwd.toRingHom) (hφ_bwd_z.symm ▸ hz_unit) a
  have hΨ_left : Ψ_bwd.comp Ψ_fwd = AlgHom.id K Az_t := by
    apply IsLocalization.algHom_ext (Submonoid.powers z)
    apply MvPolynomial.algHom_ext
    intro v
    change Ψ_bwd (Ψ_fwd (ι (MvPolynomial.X v))) = ι (MvPolynomial.X v)
    rw [hΨ_fwd_ι]
    cases v with
    | none =>
      change Ψ_bwd (φ_fwd z) = ι z
      rw [hφ_fwd_z, hΨ_bwd_ι, hφ_bwd_z]
    | some t =>
      have hx : φ_fwd (MvPolynomial.X (some t)) = ι (MvPolynomial.X (some t)) * (ι z) ^ w (some t) :=
        MvPolynomial.aeval_X _ (some t)
      have hx' : φ_bwd (MvPolynomial.X (some t)) = ι (MvPolynomial.X (some t)) * z_inv ^ w (some t) :=
        MvPolynomial.aeval_X _ (some t)
      rw [hx, map_mul, map_pow, hΨ_bwd_ι, hΨ_bwd_ι, hx', hφ_bwd_z, mul_assoc, ← mul_pow,
        hz_mul_inv, one_pow, mul_one]
  have hΨ_right : Ψ_fwd.comp Ψ_bwd = AlgHom.id K Az_t := by
    apply IsLocalization.algHom_ext (Submonoid.powers z)
    apply MvPolynomial.algHom_ext
    intro v
    change Ψ_fwd (Ψ_bwd (ι (MvPolynomial.X v))) = ι (MvPolynomial.X v)
    rw [hΨ_bwd_ι]
    cases v with
    | none =>
      change Ψ_fwd (φ_bwd z) = ι z
      rw [hφ_bwd_z, hΨ_fwd_ι, hφ_fwd_z]
    | some t =>
      have hx : φ_fwd (MvPolynomial.X (some t)) = ι (MvPolynomial.X (some t)) * (ι z) ^ w (some t) :=
        MvPolynomial.aeval_X _ (some t)
      have hx' : φ_bwd (MvPolynomial.X (some t)) = ι (MvPolynomial.X (some t)) * z_inv ^ w (some t) :=
        MvPolynomial.aeval_X _ (some t)
      have hΨ_zinv : Ψ_fwd z_inv = z_inv := by
        apply hz_unit.mul_left_cancel
        have h1 : ι z * Ψ_fwd z_inv = Ψ_fwd (ι z * z_inv) := by
          rw [map_mul, hΨ_fwd_ι, hφ_fwd_z]
        rw [h1, hz_inv_mul, map_one]
      rw [hx', map_mul, map_pow, hΨ_fwd_ι, hx, hΨ_zinv, mul_assoc, ← mul_pow,
        hz_inv_mul, one_pow, mul_one]
  let Ψ : Az_t ≃ₐ[K] Az_t := AlgEquiv.ofAlgHom Ψ_fwd Ψ_bwd hΨ_right hΨ_left
  let dehom : A_t →ₐ[K] B_t := MvPolynomial.aeval (Option.elim' (1 : B_t) MvPolynomial.X)
  let embed : B_t →ₐ[K] A_t := MvPolynomial.rename Option.some
  have hφ_fwd_hom : ∀ F : A_t, F.IsWeightedHomogeneous w d →
      φ_fwd F = (ι z) ^ d * ι (embed (dehom F)) := by
    intro F hF
    rw [F.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hwe : Finsupp.weight w e = d := hF (MvPolynomial.mem_support_iff.mp he)
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_mul,
      Finsupp.prod, map_prod, map_prod, map_prod, map_prod]
    have hprod :
        ∏ v ∈ e.support, φ_fwd (MvPolynomial.X v ^ e v) =
          (ι z) ^ (Finsupp.weight w e) *
            ∏ v ∈ e.support, ι (embed (dehom (MvPolynomial.X v ^ e v))) := by
      rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_pow, map_pow, map_pow, map_pow]
      cases v with
      | none =>
        have h2 : dehom (MvPolynomial.X none) = 1 := MvPolynomial.aeval_X _ none
        rw [hφ_fwd_z, h2, map_one, map_one, one_pow, mul_one, hw_z, smul_eq_mul, mul_one]
      | some t =>
        have h1 : φ_fwd (MvPolynomial.X (some t)) = ι (MvPolynomial.X (some t)) * (ι z) ^ w (some t) :=
          MvPolynomial.aeval_X _ (some t)
        have h2 : dehom (MvPolynomial.X (some t)) = MvPolynomial.X t := MvPolynomial.aeval_X _ (some t)
        have h3 : embed (MvPolynomial.X t) = MvPolynomial.X (some t) := MvPolynomial.rename_X _ t
        rw [h1, h2, h3, mul_pow, ← pow_mul, smul_eq_mul, mul_comm (w (some t)) (e (some t)), mul_comm]
    rw [hwe] at hprod
    rw [hprod]
    have hC : φ_fwd (MvPolynomial.C (F.coeff e)) = ι (embed (dehom (MvPolynomial.C (F.coeff e)))) := by
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, AlgHom.commutes, AlgHom.commutes]
    rw [hC]; ring
  have hblock_prime : ∀ r : Fin β,
      ∃ h₀ : MvPolynomial (Fin (sz r)) K,
        MvPolynomial.rename (fun j : Fin (sz r) => (some ⟨r, j⟩ : σ_t)) h₀ = embed (dehom (H r)) ∧
        (Ideal.span ({h₀} : Set (MvPolynomial (Fin (sz r)) K))).IsPrime := by
    intro r
    let proj_r : B_t →ₐ[K] MvPolynomial (Fin (sz r)) K :=
      MvPolynomial.aeval fun t : τ_t =>
        if h : t.1 = r then MvPolynomial.X (h ▸ t.2) else 0
    let h₀ : MvPolynomial (Fin (sz r)) K := proj_r (dehom (H r))
    have hren : MvPolynomial.rename (fun j : Fin (sz r) => (some ⟨r, j⟩ : σ_t)) h₀ =
        embed (dehom (H r)) := by
      have hdehom_vars : ∀ t ∈ (dehom (H r)).vars, t.1 = r := by
        intro t ht
        have hsub := vars_aeval_subset (Option.elim' (1 : B_t) MvPolynomial.X) (H r) ht
        rw [Finset.mem_biUnion] at hsub
        rcases hsub with ⟨v, hv, htv⟩
        rcases hH_vars r v hv with rfl | ⟨j, rfl⟩
        · simp at htv
        · simp only [Option.elim'_some, MvPolynomial.vars_X, Finset.mem_singleton] at htv
          subst htv; rfl
      have h1 : MvPolynomial.rename (fun j : Fin (sz r) => (⟨r, j⟩ : τ_t)) h₀ = dehom (H r) := by
        have hcomp : (MvPolynomial.rename (fun j : Fin (sz r) => (⟨r, j⟩ : τ_t))).comp proj_r =
            MvPolynomial.aeval (fun t : τ_t => if t.1 = r then MvPolynomial.X t else (0 : B_t)) := by
          apply MvPolynomial.algHom_ext
          intro t
          simp only [AlgHom.comp_apply, proj_r, MvPolynomial.aeval_X]
          split_ifs with ht
          · subst ht; simp
          · simp
        change ((MvPolynomial.rename (fun j : Fin (sz r) => (⟨r, j⟩ : τ_t))).comp proj_r) (dehom (H r)) =
          dehom (H r)
        rw [hcomp]
        conv_rhs => rw [← MvPolynomial.aeval_X_left_apply (dehom (H r))]
        refine aeval_eq_of_eq_on_vars _ _ _ fun t ht => ?_
        simp [hdehom_vars t ht]
      calc MvPolynomial.rename (fun j : Fin (sz r) => (some ⟨r, j⟩ : σ_t)) h₀
          = embed (MvPolynomial.rename (fun j : Fin (sz r) => (⟨r, j⟩ : τ_t)) h₀) := by
            dsimp only [embed]
            rw [MvPolynomial.rename_rename]
            rfl
        _ = embed (dehom (H r)) := by rw [h1]
    refine ⟨h₀, hren, ?_⟩
    have hP_A : (Ideal.span ({H r} : Set A_t)).IsPrime :=
      (Ideal.span_singleton_prime (hH_irred r).ne_zero).mpr (hH_irred r).prime
    have hz_notmem : z ∉ Ideal.span ({H r} : Set A_t) := by
      intro hmem
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨q, hq⟩
      have hu : IsUnit q := by
        rcases prime_X_none.irreducible.isUnit_or_isUnit hq with hu | hu
        · exact absurd hu (hH_irred r).not_isUnit
        · exact hu
      exact hH_nz r ⟨↑hu.unit⁻¹, by
        change H r = z * ↑hu.unit⁻¹
        rw [hq, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
    have hdisj_z : Disjoint (Submonoid.powers z : Set A_t) (Ideal.span ({H r} : Set A_t) : Set A_t) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hmem
      exact hz_notmem (hP_A.mem_of_pow_mem n hmem)
    have hP_Az : (Ideal.map (algebraMap A_t Az_t) (Ideal.span ({H r} : Set A_t))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers z) Az_t _ hP_A hdisj_z
    have hmap_Hr : Ideal.map (algebraMap A_t Az_t) (Ideal.span ({H r} : Set A_t)) =
        Ideal.span ({ι (H r)} : Set Az_t) := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    have hΨ_img : Ideal.comap Ψ.symm.toRingHom (Ideal.span ({ι (H r)} : Set Az_t)) =
        Ideal.span ({ι (embed (dehom (H r)))} : Set Az_t) := by
      ext x
      simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
      have hHr : Ψ (ι (H r)) = (ι z) ^ d * ι (embed (dehom (H r))) := by
        change Ψ_fwd (ι (H r)) = _
        rw [hΨ_fwd_ι, hφ_fwd_hom (H r) (hH_hom r)]
      constructor
      · rintro ⟨q, hq⟩
        have hx : x = Ψ (ι (H r) * q) := by simpa using congrArg Ψ hq
        rw [hx, map_mul, hHr]
        exact ⟨(ι z) ^ d * Ψ q, by ring⟩
      · rintro ⟨q, rfl⟩
        have hHr' : Ψ.symm (ι (embed (dehom (H r)))) = Ψ.symm (z_inv ^ d) * ι (H r) := by
          apply Ψ.injective
          rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hHr, ← mul_assoc,
            ← mul_pow, hz_mul_inv, one_pow, one_mul]
        refine ⟨Ψ.symm (z_inv ^ d) * Ψ.symm q, ?_⟩
        change Ψ.symm (ι (embed (dehom (H r))) * q) = _
        rw [map_mul, hHr']; ring
    have hP_dehom : (Ideal.span ({ι (embed (dehom (H r)))} : Set Az_t)).IsPrime := by
      rw [← hΨ_img]
      exact (hmap_Hr ▸ hP_Az).comap Ψ.symm.toRingHom
    let inc_r : MvPolynomial (Fin (sz r)) K →ₐ[K] Az_t :=
      ι.comp (MvPolynomial.rename (fun j : Fin (sz r) => (some ⟨r, j⟩ : σ_t)))
    let π_r_A : A_t →ₐ[K] MvPolynomial (Fin (sz r)) K :=
      MvPolynomial.aeval fun v : σ_t =>
        match v with
        | none => 1
        | some t => if h : t.1 = r then MvPolynomial.X (h ▸ t.2) else 0
    have hπ_r_z : π_r_A z = 1 := MvPolynomial.aeval_X _ none
    let π_r : Az_t →ₐ[K] MvPolynomial (Fin (sz r)) K :=
      IsLocalization.Away.liftAlgHom (S := Az_t) z (f := π_r_A) (by rw [hπ_r_z]; exact isUnit_one)
    have hπ_inc : ∀ p : MvPolynomial (Fin (sz r)) K, π_r (inc_r p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [inc_r, π_r]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p j hp =>
        rw [map_mul, map_mul, hp]
        congr 1
        have hX : inc_r (MvPolynomial.X j) = ι (MvPolynomial.X (some ⟨r, j⟩)) := by
          change ι (MvPolynomial.rename (fun j : Fin (sz r) => (some ⟨r, j⟩ : σ_t)) (MvPolynomial.X j)) = _
          rw [MvPolynomial.rename_X]
        rw [hX]
        have h1 : π_r (ι (MvPolynomial.X (some ⟨r, j⟩))) = π_r_A (MvPolynomial.X (some ⟨r, j⟩)) :=
          IsLocalization.Away.lift_eq (S := Az_t) z (g := π_r_A.toRingHom)
            (by change IsUnit (π_r_A z); rw [hπ_r_z]; exact isUnit_one) _
        rw [h1]
        dsimp only [π_r_A]
        rw [MvPolynomial.aeval_X]
        simp only [dite_true]
    have hcomap : Ideal.comap inc_r.toRingHom (Ideal.span ({ι (embed (dehom (H r)))} : Set Az_t)) =
        Ideal.span ({h₀} : Set (MvPolynomial (Fin (sz r)) K)) := by
      ext p
      simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨q, hq⟩
        have h1 := congrArg π_r hq
        change π_r (inc_r p) = π_r (ι (embed (dehom (H r))) * q) at h1
        rw [hπ_inc p, map_mul, ← hren] at h1
        change p = π_r (inc_r h₀) * π_r q at h1
        rw [hπ_inc h₀] at h1
        exact ⟨π_r q, h1⟩
      · rintro ⟨q, rfl⟩
        refine ⟨inc_r q, ?_⟩
        change inc_r (h₀ * q) = _
        rw [map_mul]
        congr 1
        simp only [inc_r, AlgHom.comp_apply, hren]
    rw [← hcomap]
    exact hP_dehom.comap inc_r.toRingHom
  obtain ⟨h_s, h_s_eq, h_s_prime⟩ := hblock_prime s
  obtain ⟨h_s', h_s'_eq, h_s'_prime⟩ := hblock_prime s'
  let J : Ideal Az_t := Ideal.span ({ι (embed (dehom (H s))), ι (embed (dehom (H s')))} : Set Az_t)
  have hJ_prime : J.IsPrime := by
    have h := isPrime_span_two_disjoint_away sz hss' h_s h_s' h_s_prime h_s'_prime
    simpa only [h_s_eq, h_s'_eq] using h
  have hI_map_eq : I.map ι.toRingHom = Ideal.comap Ψ.toRingHom J := by
    ext x
    rw [Ideal.mem_comap]
    have hmap : I.map ι.toRingHom = Ideal.span ({ι (H s), ι (H s')} : Set Az_t) := by
      simp [I, Ideal.map_span]
    rw [hmap, Ideal.mem_span_pair, Ideal.mem_span_pair]
    have hHs_img : Ψ (ι (H s)) = (ι z) ^ d * ι (embed (dehom (H s))) := by
      change Ψ_fwd (ι (H s)) = _
      rw [hΨ_fwd_ι, hφ_fwd_hom (H s) (hH_hom s)]
    have hHs'_img : Ψ (ι (H s')) = (ι z) ^ d * ι (embed (dehom (H s'))) := by
      change Ψ_fwd (ι (H s')) = _
      rw [hΨ_fwd_ι, hφ_fwd_hom (H s') (hH_hom s')]
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨Ψ a * (ι z) ^ d, Ψ b * (ι z) ^ d, ?_⟩
      change _ = Ψ (a * ι (H s) + b * ι (H s'))
      rw [map_add, map_mul, map_mul, hHs_img, hHs'_img]; ring
    · rintro ⟨a, b, hab⟩
      have hx : x = Ψ.symm (a * ι (embed (dehom (H s))) + b * ι (embed (dehom (H s')))) := by
        simpa using (congrArg Ψ.symm hab).symm
      have h1 : Ψ.symm (ι (embed (dehom (H s)))) = Ψ.symm (z_inv ^ d) * ι (H s) := by
        apply Ψ.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hHs_img, ← mul_assoc,
          ← mul_pow, hz_mul_inv, one_pow, one_mul]
      have h2 : Ψ.symm (ι (embed (dehom (H s')))) = Ψ.symm (z_inv ^ d) * ι (H s') := by
        apply Ψ.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hHs'_img, ← mul_assoc,
          ← mul_pow, hz_mul_inv, one_pow, one_mul]
      refine ⟨Ψ.symm a * Ψ.symm (z_inv ^ d), Ψ.symm b * Ψ.symm (z_inv ^ d), ?_⟩
      rw [hx, map_add, map_mul, map_mul, h1, h2]; ring
  have hI_map_prime : (I.map ι.toRingHom).IsPrime := by
    rw [hI_map_eq]
    exact hJ_prime.comap Ψ.toRingHom
  have hI_comap : I = Ideal.comap ι.toRingHom (I.map ι.toRingHom) := by
    refine le_antisymm Ideal.le_comap_map fun a ha => ?_
    rw [Ideal.mem_comap] at ha
    change algebraMap A_t Az_t a ∈ I.map (algebraMap A_t Az_t) at ha
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers z) Az_t] at ha
    rcases ha with ⟨_, ⟨n, rfl⟩, hzn⟩
    induction n generalizing a with
    | zero => simpa using hzn
    | succ n ih =>
      apply ih
      have h1 : z * (z ^ n * a) ∈ I := by
        simpa only [pow_succ', mul_assoc] using hzn
      exact anchor_z_nzd sz H hH_nz hH_vars hss' (z ^ n * a) h1
  change I.IsPrime
  rw [hI_comap]
  exact hI_map_prime.comap ι.toRingHom

/-! ## 4. Lemma 6.5: Disjoint-Block Algebraic Field Intersection -/

/-- The relative algebraic closure of a subfield `F ≤ L` inside a field `L`. -/
private def relAlgClosure {L : Type*} [Field L] (F : Subfield L) : Subfield L where
  carrier := { x : L | IsIntegral F x }
  zero_mem' := isIntegral_zero
  one_mem' := isIntegral_one
  add_mem' := fun ha hb => ha.add hb
  neg_mem' := fun ha => ha.neg
  mul_mem' := fun ha hb => ha.mul hb
  inv_mem' := fun {a} ha => ha.inv

/-- If `x ∈ S ≤ L` is integral over `F ≤ S` as an element of `L`, then `x` is integral over `F`
as an element of `S`. -/
private lemma isIntegral_subfield_of_isIntegral {L : Type*} [Field L]
    {F S : Subfield L} (hFS : F ≤ S) (x : S) (hx : IsIntegral F (x : L)) :
    let : Algebra F S := (Subfield.inclusion hFS).toAlgebra
    IsIntegral F x := by
  let : Algebra F S := (Subfield.inclusion hFS).toAlgebra
  rcases hx with ⟨p, hp_monic, hp_eval⟩
  refine ⟨p, hp_monic, ?_⟩
  apply Subtype.val_injective
  change (S.subtype : S →+* L) (Polynomial.eval₂ (algebraMap F S) x p) = 0
  rw [Polynomial.hom_eval₂]
  exact hp_eval

/-- Inside an algebraically closed field `L`, the relative algebraic closure of any subfield `F`
is algebraically closed. -/
private lemma isAlgClosed_relAlgClosure {L : Type*} [Field L] [IsAlgClosed L] (F : Subfield L) :
    IsAlgClosed (relAlgClosure F) := by
  have hF_le : F ≤ relAlgClosure F := fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : F))
  let : Algebra F (relAlgClosure F) := (Subfield.inclusion hF_le).toAlgebra
  have : IsScalarTower F (relAlgClosure F) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral F (relAlgClosure F) :=
    ⟨fun x => isIntegral_subfield_of_isIntegral hF_le x x.2⟩
  refine IsAlgClosed.of_exists_root (relAlgClosure F) fun p hp_monic hp_irred => ?_
  have hp_deg : (Polynomial.map (relAlgClosure F).subtype p).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Subtype.val_injective]
    intro h0
    have hnd : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnd
    have hlc : p.coeff 0 = 1 := by
      have := hp_monic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hnd] at this
    exact hp_irred.not_isUnit (by rw [hC, hlc, map_one]; exact isUnit_one)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (Polynomial.map (relAlgClosure F).subtype p) hp_deg
  have hy_int_rel : IsIntegral (relAlgClosure F) y :=
    ⟨p, hp_monic, by rwa [Polynomial.eval₂_eq_eval_map]⟩
  have hy_int_F : IsIntegral F y := isIntegral_trans _ hy_int_rel
  refine ⟨⟨y, hy_int_F⟩, ?_⟩
  apply Subtype.val_injective
  have h1 := Polynomial.eval_map_apply (relAlgClosure F).subtype (p := p) (x := ⟨y, hy_int_F⟩)
  change (relAlgClosure F).subtype (p.eval ⟨y, hy_int_F⟩) = 0
  rw [← h1]
  exact hy

/-- Every polynomial over an integral extension `K / F` is integral over `MvPolynomial σ F`. -/
private lemma mvPolynomial_isIntegral_of_isIntegral {F K : Type*} [CommRing F] [CommRing K]
    [Algebra F K] [Algebra.IsIntegral F K] (σ : Type*) (p : MvPolynomial σ K) :
    letI : Algebra (MvPolynomial σ F) (MvPolynomial σ K) :=
      (MvPolynomial.map (algebraMap F K)).toAlgebra
    IsIntegral (MvPolynomial σ F) p := by
  let : Algebra (MvPolynomial σ F) (MvPolynomial σ K) :=
    (MvPolynomial.map (algebraMap F K)).toAlgebra
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨g, hg_monic, hg_eval⟩ := Algebra.IsIntegral.isIntegral (R := F) c
    refine ⟨g.map MvPolynomial.C, hg_monic.map MvPolynomial.C, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (MvPolynomial σ F) (MvPolynomial σ K)).comp MvPolynomial.C =
        MvPolynomial.C.comp (algebraMap F K) :=
      RingHom.ext fun a => MvPolynomial.map_C (algebraMap F K) a
    rw [hcomp, ← Polynomial.eval₂_map, Polynomial.eval₂_hom, ← Polynomial.eval₂_eq_eval_map,
      hg_eval, map_zero]
  | add p q hp hq => exact hp.add hq
  | mul_X p i hp =>
    have hX : IsIntegral (MvPolynomial σ F) (MvPolynomial.X i : MvPolynomial σ K) := by
      have : (MvPolynomial.X i : MvPolynomial σ K) =
          algebraMap (MvPolynomial σ F) (MvPolynomial σ K) (MvPolynomial.X i) := by
        change MvPolynomial.X i = MvPolynomial.map (algebraMap F K) (MvPolynomial.X i)
        simp
      rw [this]
      exact isIntegral_algebraMap
    exact hp.mul hX

/-- In an integral extension of domains `A → B`, any nonzero element `b ∈ B` satisfies a relation
`b * q = a` with `a ∈ A \ {0}` (nonzero constant term of a minimal-degree monic polynomial). -/
private lemma exists_dvd_algebraMap_ne_zero_of_isIntegral {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [Algebra A B] {b : B} (hb : b ≠ 0) (hint : IsIntegral A b) :
    ∃ a : A, algebraMap A B a ≠ 0 ∧ b ∣ algebraMap A B a := by
  classical
  have hex : ∃ n : ℕ, ∃ g : Polynomial A, g.Monic ∧ g.natDegree = n ∧ Polynomial.aeval b g = 0 := by
    rcases hint with ⟨g, hg1, hg2⟩
    exact ⟨g.natDegree, g, hg1, rfl, hg2⟩
  let n := Nat.find hex
  obtain ⟨g, hg_monic, hg_deg, hg_eval⟩ := Nat.find_spec hex
  have : Nontrivial A := RingHom.domain_nontrivial (algebraMap A B)
  have hconst_ne : algebraMap A B (g.coeff 0) ≠ 0 := by
    intro h0
    let g₁ := g - Polynomial.C (g.coeff 0)
    have hg1_coeff0 : g₁.coeff 0 = 0 := by simp [g₁]
    have hg1_eval : Polynomial.aeval b g₁ = 0 := by
      simp [g₁, hg_eval, h0]
    have hg1_deg : g₁.natDegree = g.natDegree := by
      by_cases hn0 : n = 0
      · have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic (hg_deg.trans hn0)
        rw [hg1, map_one] at hg_eval
        exact absurd hg_eval one_ne_zero
      · have hpos : 0 < g.natDegree := by omega
        have hlt : (Polynomial.C (g.coeff 0)).natDegree < g.natDegree := by
          simpa using hpos
        exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
    have hg1_monic : g₁.Monic := by
      by_cases hn0 : n = 0
      · have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic (hg_deg.trans hn0)
        rw [hg1, map_one] at hg_eval
        exact absurd hg_eval one_ne_zero
      · have hpos : 0 < g.natDegree := by omega
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hg1_deg, Polynomial.coeff_sub,
          Polynomial.coeff_C, ite_eq_right (by omega), sub_zero]
        exact hg_monic.leadingCoeff
    rcases Polynomial.X_dvd_iff.mpr hg1_coeff0 with ⟨q, hq⟩
    have hq_monic : q.Monic := by
      have h1 : (Polynomial.X * q).leadingCoeff = 1 := hq ▸ hg1_monic
      rw [mul_comm, Polynomial.leadingCoeff_mul_X] at h1
      exact h1
    have hq_eval : Polynomial.aeval b q = 0 := by
      have h1 : b * Polynomial.aeval b q = 0 := by
        simpa [hq, map_mul, Polynomial.aeval_X] using hg1_eval
      exact (mul_eq_zero.mp h1).resolve_left hb
    have hq_deg : q.natDegree < n := by
      have h1 : g₁.natDegree = q.natDegree + 1 := by
        rw [hq, Polynomial.natDegree_X_mul hq_monic.ne_zero]
      omega
    exact Nat.find_min hex hq_deg ⟨q, hq_monic, rfl, hq_eval⟩
  have hsub : Polynomial.X ∣ g - Polynomial.C (g.coeff 0) := by
    rw [Polynomial.X_dvd_iff]; simp
  rcases hsub with ⟨q, hq⟩
  refine ⟨g.coeff 0, hconst_ne, -Polynomial.aeval b q, ?_⟩
  have h1 : Polynomial.aeval b g - algebraMap A B (g.coeff 0) = b * Polynomial.aeval b q := by
    simpa [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using
      congrArg (Polynomial.aeval b) hq
  rw [hg_eval, zero_sub] at h1
  linear_combination -h1

/-- Algebraic independence over `F` transfers to any algebraic (integral) extension `K / F`. -/
private lemma algebraicIndependent_of_isIntegral {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L] [Algebra.IsIntegral F K]
    {σ : Type*} {v : σ → L} (hv : AlgebraicIndependent F v) :
    AlgebraicIndependent K v := by
  rw [algebraicIndependent_iff_injective_aeval] at hv ⊢
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  letI : Algebra (MvPolynomial σ F) (MvPolynomial σ K) :=
    (MvPolynomial.map (algebraMap F K)).toAlgebra
  have hint := mvPolynomial_isIntegral_of_isIntegral (F := F) (K := K) σ p
  obtain ⟨a, ha_ne, q, hq⟩ := exists_dvd_algebraMap_ne_zero_of_isIntegral hp0 hint
  have ha0 : MvPolynomial.aeval v a = 0 := by
    have h1 : MvPolynomial.aeval v (algebraMap (MvPolynomial σ F) (MvPolynomial σ K) a) = 0 := by
      rw [hq, map_mul, hp, zero_mul]
    have hcomp : (MvPolynomial.aeval (R := K) v).toRingHom.comp (MvPolynomial.map (algebraMap F K)) =
        (MvPolynomial.aeval (R := F) v).toRingHom := by
      ext c
      · simp [IsScalarTower.algebraMap_apply F K L]
      · simp
    have h2 : MvPolynomial.aeval v (MvPolynomial.map (algebraMap F K) a) = MvPolynomial.aeval v a :=
      congrArg (fun f : MvPolynomial σ F →+* L => f a) hcomp
    exact h2.symm.trans h1
  have ha_zero : a = 0 := hv (by simpa using ha0)
  exact ha_ne (by rw [ha_zero, map_zero])

/-- If `Sum.elim x y` is algebraically independent over `k₁`, then `x` is algebraically independent
over `k₁(y)`. -/
private lemma algebraicIndependent_over_adjoin
    {k₁ L : Type*} [Field k₁] [Field L] [Algebra k₁ L]
    {ιA ιB : Type*} (vA : ιA → L) (vB : ιB → L)
    (hAB : AlgebraicIndependent k₁ (Sum.elim vA vB)) :
    AlgebraicIndependent (IntermediateField.adjoin k₁ (Set.range vB)) vA := by
  classical
  let FA := IntermediateField.adjoin k₁ (Set.range vB)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  let R_B := MvPolynomial ιB k₁
  have hFA_frac : ∀ z ∈ FA, ∃ num den : R_B, den ≠ 0 ∧
      MvPolynomial.aeval vB den * z = MvPolynomial.aeval vB num := by
    intro z hz
    have hsub : FA.toSubfield ≤
        { carrier := { w : L | ∃ num den : R_B, den ≠ 0 ∧
            MvPolynomial.aeval vB den * w = MvPolynomial.aeval vB num }
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := by
            rintro a b ⟨n₁, d₁, hd₁, h₁⟩ ⟨n₂, d₂, hd₂, h₂⟩
            refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
            simp only [map_add, map_mul]
            linear_combination MvPolynomial.aeval vB d₂ * h₁ + MvPolynomial.aeval vB d₁ * h₂
          neg_mem' := by
            rintro a ⟨n₁, d₁, hd₁, h₁⟩
            exact ⟨-n₁, d₁, hd₁, by simp only [map_neg]; linear_combination -h₁⟩
          mul_mem' := by
            rintro a b ⟨n₁, d₁, hd₁, h₁⟩ ⟨n₂, d₂, hd₂, h₂⟩
            refine ⟨n₁ * n₂, d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
            simp only [map_mul]
            linear_combination MvPolynomial.aeval vB d₁ * a * h₂ + MvPolynomial.aeval vB n₂ * h₁
          inv_mem' := by
            rintro a ⟨n₁, d₁, hd₁, h₁⟩
            by_cases ha : a = 0
            · subst ha; exact ⟨0, 1, one_ne_zero, by simp⟩
            · have hn₁ : n₁ ≠ 0 := by
                intro h0; subst h0; simp only [map_zero] at h₁
                have hd1_ne : MvPolynomial.aeval vB d₁ ≠ 0 := by
                  intro h
                  have h' : MvPolynomial.aeval (Sum.elim vA vB) (MvPolynomial.rename Sum.inr d₁) = 0 := by
                    simpa [MvPolynomial.aeval_rename] using h
                  exact hd₁ (MvPolynomial.rename_injective Sum.inr Sum.inr_injective
                    (by simpa using algebraicIndependent_iff_injective_aeval.mp hAB h'))
                exact mul_ne_zero hd1_ne ha h₁
              refine ⟨d₁, n₁, hn₁, ?_⟩
              field_simp [ha]
              linear_combination -h₁ } := by
      change (IntermediateField.adjoin k₁ (Set.range vB)).toSubfield ≤ _
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro w (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨MvPolynomial.C c, 1, one_ne_zero, by simp⟩
      · exact ⟨MvPolynomial.X j, 1, one_ne_zero, by simp⟩
    exact hsub hz
  choose num den hden hnum using fun e : p.support => hFA_frac (p.coeff e.1).1 (p.coeff e.1).2
  let D_all : R_B := ∏ e ∈ p.support.attach, den e
  let P_AB : MvPolynomial (ιA ⊕ ιB) k₁ :=
    ∑ e ∈ p.support.attach,
      MvPolynomial.rename Sum.inr (num e * ∏ e' ∈ p.support.attach.erase e, den e') *
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial e.1 1)
  have hP_eval : MvPolynomial.aeval (Sum.elim vA vB) P_AB = 0 := by
    have h1 : MvPolynomial.aeval (Sum.elim vA vB) P_AB =
        MvPolynomial.aeval vB D_all * MvPolynomial.aeval vA p := by
      conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum, ← Finset.sum_attach p.support]
      dsimp only [P_AB]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, map_mul,
        MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.monomial_eq,
        map_mul, MvPolynomial.aeval_C, map_one, one_mul]
      have hprod : D_all = den e * ∏ e' ∈ p.support.attach.erase e, den e' :=
        (Finset.mul_prod_erase p.support.attach den he).symm
      rw [hprod, map_mul, map_prod]
      have hcomp_B : (Sum.elim vA vB) ∘ Sum.inr = vB := rfl
      have hcomp_A : (Sum.elim vA vB) ∘ Sum.inl = vA := rfl
      rw [hcomp_B, hcomp_A, map_prod]
      have hcoeff := hnum e
      have hprod_eval : MvPolynomial.aeval (R := FA) vA (Finsupp.prod e.1 fun i m' => (MvPolynomial.X i : MvPolynomial ιA FA) ^ m') =
          Finsupp.prod e.1 fun i m' => vA i ^ m' := by
        simp only [Finsupp.prod, map_prod, map_pow, MvPolynomial.aeval_X]
      have hprod_eval_k1 : MvPolynomial.aeval (R := k₁) vA (Finsupp.prod e.1 fun i m' => (MvPolynomial.X i : MvPolynomial ιA k₁) ^ m') =
          Finsupp.prod e.1 fun i m' => vA i ^ m' := by
        simp only [Finsupp.prod, map_prod, map_pow, MvPolynomial.aeval_X]
      rw [hprod_eval, hprod_eval_k1]
      change MvPolynomial.aeval vB (num e) * (∏ e' ∈ p.support.attach.erase e, MvPolynomial.aeval vB (den e')) *
        _ = MvPolynomial.aeval vB (den e) * (∏ e' ∈ p.support.attach.erase e, MvPolynomial.aeval vB (den e')) *
        ((p.coeff e.1).1 * _)
      linear_combination -hcoeff * (∏ e' ∈ p.support.attach.erase e, MvPolynomial.aeval vB (den e')) *
        (Finsupp.prod e.1 fun i m' => vA i ^ m')
    rw [h1, hp, mul_zero]
  have hP_zero : P_AB = 0 := algebraicIndependent_iff_injective_aeval.mp hAB (by simpa using hP_eval)
  ext e
  by_contra hne
  have he_mem : e ∈ p.support := MvPolynomial.mem_support_iff.mpr (by simpa using hne)
  let split := MvPolynomial.sumAlgEquiv k₁ ιA ιB
  have hsplit_inr : ∀ q : MvPolynomial ιB k₁, split (MvPolynomial.rename Sum.inr q) = MvPolynomial.C q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [split, MvPolynomial.rename_C]
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | mul_X q₁ j h₁ => rw [map_mul, map_mul, map_mul, h₁, MvPolynomial.rename_X]; simp [split]
  have hsplit_inl_mon : ∀ m : ιA →₀ ℕ,
      split (MvPolynomial.rename Sum.inl (MvPolynomial.monomial m (1 : k₁))) = MvPolynomial.monomial m 1 := by
    intro m
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, MvPolynomial.C_1, MvPolynomial.C_1,
      one_mul, one_mul, Finsupp.prod, Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, MvPolynomial.rename_X]; simp [split]
  have hcoeff_e : (split P_AB).coeff e = num ⟨e, he_mem⟩ * ∏ e' ∈ p.support.attach.erase ⟨e, he_mem⟩, den e' := by
    simp only [P_AB, map_sum, map_mul, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single ⟨e, he_mem⟩]
    · rw [hsplit_inr, hsplit_inr, ← map_mul, hsplit_inl_mon, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
    · intro e' _ he'
      rw [hsplit_inr, hsplit_inr, ← map_mul, hsplit_inl_mon, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial, ite_eq_right (fun h => he' (Subtype.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_attach _ _) h
  rw [hP_zero, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff_e
  have hprod_ne : ∏ e' ∈ p.support.attach.erase ⟨e, he_mem⟩, den e' ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e' _ => hden e'
  have hnum_zero : num ⟨e, he_mem⟩ = 0 := (mul_eq_zero.mp hcoeff_e.symm).resolve_right hprod_ne
  have hnum_eq := hnum ⟨e, he_mem⟩
  rw [hnum_zero, map_zero] at hnum_eq
  have hden_ne : MvPolynomial.aeval vB (den ⟨e, he_mem⟩) ≠ 0 := by
    intro h
    have h' : MvPolynomial.aeval (Sum.elim vA vB) (MvPolynomial.rename Sum.inr (den ⟨e, he_mem⟩)) = 0 := by
      simpa [MvPolynomial.aeval_rename] using h
    exact hden ⟨e, he_mem⟩ (MvPolynomial.rename_injective Sum.inr Sum.inr_injective
      (by simpa using algebraicIndependent_iff_injective_aeval.mp hAB h'))
  exact hne (by simpa using Subtype.ext ((mul_eq_zero.mp hnum_eq).resolve_left hden_ne))

/-- Helper for Lemma 6.5 (`m = 2`): lifts a ring hom on `EA = relAlgClosure k₁(vB)` and values on
`vA` into a ring `Loc` in which all nonzero `k₁[vA, vB]`-polynomials are units, to all of
`LA = Subfield.closure (EA ∪ range vA)`. -/
private lemma lift_subfield_to_loc
    {k₁ L Loc : Type*} [Field k₁] [Field L] [Algebra k₁ L] [CommRing Loc]
    {ιA ιB : Type*} (vA : ιA → L) (vB : ιB → L)
    (hAB : AlgebraicIndependent k₁ (Sum.elim vA vB))
    (fE : relAlgClosure (IntermediateField.adjoin k₁ (Set.range vB)).toSubfield →+* Loc)
    (fv : ιA → Loc)
    (hcompat : ∀ p : MvPolynomial (ιA ⊕ ιB) k₁, p ≠ 0 →
      IsUnit (MvPolynomial.eval₂
        (fE.comp ((algebraMap k₁ L).codRestrict _ fun c =>
          isIntegral_algebraMap (R := (IntermediateField.adjoin k₁ (Set.range vB)).toSubfield)
            (x := ⟨algebraMap k₁ L c, (IntermediateField.adjoin k₁ (Set.range vB)).algebraMap_mem c⟩)))
        (Sum.elim fv (fun j => fE ⟨vB j,
          isIntegral_algebraMap (R := (IntermediateField.adjoin k₁ (Set.range vB)).toSubfield)
            (x := ⟨vB j, IntermediateField.subset_adjoin k₁ _ ⟨j, rfl⟩⟩)⟩)) p)) :
    let FA := IntermediateField.adjoin k₁ (Set.range vB)
    let EA := relAlgClosure FA.toSubfield
    let LA := Subfield.closure ((EA : Set L) ∪ Set.range vA)
    ∃ φ : LA →+* Loc,
      (∀ a : EA, φ ⟨a.1, Subfield.subset_closure (.inl a.2)⟩ = fE a) ∧
      (∀ i : ιA, φ ⟨vA i, Subfield.subset_closure (.inr ⟨i, rfl⟩)⟩ = fv i) := by
  classical
  intro FA EA LA
  have hvA_FA : AlgebraicIndependent FA vA := algebraicIndependent_over_adjoin vA vB hAB
  have hFA_le_EA : FA.toSubfield ≤ EA := fun z hz =>
    isIntegral_algebraMap (R := FA.toSubfield) (A := L) (x := ⟨z, hz⟩)
  let : Algebra FA EA := (Subfield.inclusion hFA_le_EA).toAlgebra
  have : IsScalarTower FA EA L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral FA EA :=
    ⟨fun z => isIntegral_subfield_of_isIntegral hFA_le_EA z z.2⟩
  have hvA_EA : AlgebraicIndependent EA vA := algebraicIndependent_of_isIntegral hvA_FA
  let k₁_to_EA : k₁ →+* EA :=
    (algebraMap k₁ L).codRestrict EA fun c => hFA_le_EA (FA.algebraMap_mem c)
  let ρ : MvPolynomial ιA EA →+* Loc := MvPolynomial.eval₂Hom fE fv
  have hρ_unit : ∀ p : MvPolynomial ιA EA, p ≠ 0 → IsUnit (ρ p) := by
    intro p hp
    let : Algebra (MvPolynomial ιA FA) (MvPolynomial ιA EA) :=
      (MvPolynomial.map (algebraMap FA EA)).toAlgebra
    have hint := mvPolynomial_isIntegral_of_isIntegral (F := FA) (K := EA) ιA p
    obtain ⟨a, ha_ne, q, hq⟩ := exists_dvd_algebraMap_ne_zero_of_isIntegral hp hint
    have ha_nz : a ≠ 0 := fun h0 => ha_ne (by rw [h0, map_zero])
    let R_B := MvPolynomial ιB k₁
    have hFA_frac : ∀ z ∈ FA, ∃ num den : R_B, den ≠ 0 ∧
        MvPolynomial.aeval vB den * z = MvPolynomial.aeval vB num := by
      intro z hz
      have hsub : FA.toSubfield ≤
          { carrier := { w : L | ∃ num den : R_B, den ≠ 0 ∧
              MvPolynomial.aeval vB den * w = MvPolynomial.aeval vB num }
            zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
            one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
            add_mem' := by
              rintro a b ⟨n₁, d₁, hd₁, h₁⟩ ⟨n₂, d₂, hd₂, h₂⟩
              refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
              simp only [map_add, map_mul]
              linear_combination MvPolynomial.aeval vB d₂ * h₁ + MvPolynomial.aeval vB d₁ * h₂
            neg_mem' := by
              rintro a ⟨n₁, d₁, hd₁, h₁⟩
              exact ⟨-n₁, d₁, hd₁, by simp only [map_neg]; linear_combination -h₁⟩
            mul_mem' := by
              rintro a b ⟨n₁, d₁, hd₁, h₁⟩ ⟨n₂, d₂, hd₂, h₂⟩
              refine ⟨n₁ * n₂, d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
              simp only [map_mul]
              linear_combination MvPolynomial.aeval vB d₁ * a * h₂ + MvPolynomial.aeval vB n₂ * h₁
            inv_mem' := by
              rintro a ⟨n₁, d₁, hd₁, h₁⟩
              by_cases ha' : a = 0
              · subst ha'; exact ⟨0, 1, one_ne_zero, by simp⟩
              · have hn₁ : n₁ ≠ 0 := by
                  intro h0; subst h0; simp only [map_zero] at h₁
                  have hd1_ne : MvPolynomial.aeval vB d₁ ≠ 0 := by
                    intro h
                    have h' : MvPolynomial.aeval (Sum.elim vA vB) (MvPolynomial.rename Sum.inr d₁) = 0 := by
                      simpa [MvPolynomial.aeval_rename] using h
                    exact hd₁ (MvPolynomial.rename_injective Sum.inr Sum.inr_injective
                      (by simpa using algebraicIndependent_iff_injective_aeval.mp hAB h'))
                  exact mul_ne_zero hd1_ne ha' h₁
                refine ⟨d₁, n₁, hn₁, ?_⟩
                field_simp [ha']
                linear_combination -h₁ } := by
        change (IntermediateField.adjoin k₁ (Set.range vB)).toSubfield ≤ _
        rw [IntermediateField.adjoin_toSubfield]
        refine Subfield.closure_le.mpr ?_
        rintro w (⟨c, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨MvPolynomial.C c, 1, one_ne_zero, by simp⟩
        · exact ⟨MvPolynomial.X j, 1, one_ne_zero, by simp⟩
      exact hsub hz
    choose num den hden hnum using fun e : a.support => hFA_frac (a.coeff e.1).1 (a.coeff e.1).2
    let D_all : R_B := ∏ e ∈ a.support.attach, den e
    let P_AB : MvPolynomial (ιA ⊕ ιB) k₁ :=
      ∑ e ∈ a.support.attach,
        MvPolynomial.rename Sum.inr (num e * ∏ e' ∈ a.support.attach.erase e, den e') *
        MvPolynomial.rename Sum.inl (MvPolynomial.monomial e.1 1)
    have hP_ne : P_AB ≠ 0 := by
      intro h0
      obtain ⟨e, he⟩ : a.support.Nonempty := MvPolynomial.support_nonempty.mpr ha_nz
      let split := MvPolynomial.sumAlgEquiv k₁ ιA ιB
      have hsplit_inr : ∀ q : MvPolynomial ιB k₁, split (MvPolynomial.rename Sum.inr q) = MvPolynomial.C q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [split, MvPolynomial.rename_C]
        | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        | mul_X q₁ j h₁ => rw [map_mul, map_mul, map_mul, h₁, MvPolynomial.rename_X]; simp [split]
      have hsplit_inl_mon : ∀ m : ιA →₀ ℕ,
          split (MvPolynomial.rename Sum.inl (MvPolynomial.monomial m (1 : k₁))) = MvPolynomial.monomial m 1 := by
        intro m
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, MvPolynomial.C_1, MvPolynomial.C_1,
          one_mul, one_mul, Finsupp.prod, Finsupp.prod, map_prod, map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow, map_pow, MvPolynomial.rename_X]; simp [split]
      have hcoeff_e : (split P_AB).coeff e = num ⟨e, he⟩ * ∏ e' ∈ a.support.attach.erase ⟨e, he⟩, den e' := by
        simp only [P_AB, map_sum, map_mul, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single ⟨e, he⟩]
        · rw [hsplit_inr, hsplit_inr, ← map_mul, hsplit_inl_mon, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_monomial]
          simp
        · intro e' _ he'
          rw [hsplit_inr, hsplit_inr, ← map_mul, hsplit_inl_mon, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_monomial, ite_eq_right (fun h => he' (Subtype.ext h)), mul_zero]
        · intro h; exact absurd (Finset.mem_attach _ _) h
      rw [h0, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff_e
      have hprod_ne : ∏ e' ∈ a.support.attach.erase ⟨e, he⟩, den e' ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun e' _ => hden e'
      have hnum_zero : num ⟨e, he⟩ = 0 := (mul_eq_zero.mp hcoeff_e.symm).resolve_right hprod_ne
      have hnum_eq := hnum ⟨e, he⟩
      rw [hnum_zero, map_zero] at hnum_eq
      have hden_ne : MvPolynomial.aeval vB (den ⟨e, he⟩) ≠ 0 := by
        intro h
        have h' : MvPolynomial.aeval (Sum.elim vA vB) (MvPolynomial.rename Sum.inr (den ⟨e, he⟩)) = 0 := by
          simpa [MvPolynomial.aeval_rename] using h
        exact hden ⟨e, he⟩ (MvPolynomial.rename_injective Sum.inr Sum.inr_injective
          (by simpa using algebraicIndependent_iff_injective_aeval.mp hAB h'))
      have ha_e0 : (a.coeff e).1 = 0 := (mul_eq_zero.mp hnum_eq).resolve_left hden_ne
      exact (MvPolynomial.mem_support_iff.mp he) (Subtype.ext ha_e0)
    let evAB : MvPolynomial (ιA ⊕ ιB) k₁ →+* Loc :=
      MvPolynomial.eval₂Hom (fE.comp k₁_to_EA)
        (Sum.elim fv (fun j => fE ⟨vB j, hFA_le_EA (IntermediateField.subset_adjoin k₁ _ ⟨j, rfl⟩)⟩))
    have hP_unit : IsUnit (evAB P_AB) := hcompat P_AB hP_ne
    have hRB_mem : ∀ r : R_B, MvPolynomial.aeval vB r ∈ EA := fun r => hFA_le_EA (by
      induction r using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C]; exact FA.algebraMap_mem c
      | add u w hu hw => rw [map_add]; exact FA.add_mem hu hw
      | mul_X u j hu => rw [map_mul, MvPolynomial.aeval_X]; exact FA.mul_mem hu (IntermediateField.subset_adjoin k₁ _ ⟨j, rfl⟩))
    have hB_eval : ∀ r : R_B, evAB (MvPolynomial.rename Sum.inr r) = fE ⟨MvPolynomial.aeval vB r, hRB_mem r⟩ := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
        simp only [evAB, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.aeval_C]
        rfl
      | add r₁ r₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂, ← map_add]
        congr 1; apply Subtype.ext
        change MvPolynomial.aeval vB r₁ + MvPolynomial.aeval vB r₂ = MvPolynomial.aeval vB (r₁ + r₂)
        exact (map_add _ _ _).symm
      | mul_X r₁ j h₁ =>
        rw [map_mul, map_mul, h₁, MvPolynomial.rename_X]
        simp only [evAB, MvPolynomial.eval₂Hom_X', Sum.elim_inr]
        rw [← map_mul]
        congr 1; apply Subtype.ext
        change MvPolynomial.aeval vB r₁ * vB j = MvPolynomial.aeval vB (r₁ * MvPolynomial.X j)
        rw [map_mul, MvPolynomial.aeval_X]
    have hA_mon : ∀ e : ιA →₀ ℕ,
        evAB (MvPolynomial.rename Sum.inl (MvPolynomial.monomial e 1)) = ρ (MvPolynomial.monomial e 1) := by
      intro e
      simp only [evAB, ρ, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod, map_prod, map_pow, MvPolynomial.rename_X,
        MvPolynomial.eval₂Hom_X', Sum.elim_inl]
    have h_rhs : ρ (algebraMap (MvPolynomial ιA FA) (MvPolynomial ιA EA) a) =
        ∑ e ∈ a.support.attach, fE (algebraMap FA EA (a.coeff e.1)) * ρ (MvPolynomial.monomial e.1 1) := by
      conv_lhs => rw [a.as_sum, map_sum, map_sum, ← Finset.sum_attach a.support]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
      congr 1
      · change ρ (MvPolynomial.map (algebraMap FA EA) (MvPolynomial.C (a.coeff e.1))) = _
        rw [MvPolynomial.map_C]; exact MvPolynomial.eval₂Hom_C fE fv _
      · simp only [Finsupp.prod, map_prod, map_pow, ρ]
        refine Finset.prod_congr rfl fun i _ => ?_
        change (MvPolynomial.eval₂Hom fE fv (MvPolynomial.map (algebraMap FA EA) (MvPolynomial.X i))) ^ e.1 i = _
        rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
    have heval_eq : evAB P_AB =
        fE ⟨MvPolynomial.aeval vB D_all, hRB_mem D_all⟩ *
          ρ (algebraMap (MvPolynomial ιA FA) (MvPolynomial ιA EA) a) := by
      rw [h_rhs, Finset.mul_sum]
      dsimp only [P_AB]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [map_mul, hB_eval, hA_mon e.1, ← mul_assoc, ← map_mul]
      congr 2
      apply Subtype.ext
      have hprod : D_all = den e * ∏ e' ∈ a.support.attach.erase e, den e' :=
        (Finset.mul_prod_erase a.support.attach den he).symm
      change MvPolynomial.aeval vB (num e * ∏ e' ∈ a.support.attach.erase e, den e') =
        MvPolynomial.aeval vB D_all * (a.coeff e.1).1
      rw [hprod, map_mul, map_mul]
      have hcoeff := hnum e
      linear_combination -hcoeff * MvPolynomial.aeval vB (∏ e' ∈ a.support.attach.erase e, den e')
    rw [heval_eq, hq, map_mul] at hP_unit
    have hmul_eq : fE ⟨MvPolynomial.aeval vB D_all, hRB_mem D_all⟩ * (ρ p * ρ q) =
        ρ p * (fE ⟨MvPolynomial.aeval vB D_all, hRB_mem D_all⟩ * ρ q) := by ring
    rw [hmul_eq] at hP_unit
    exact isUnit_of_mul_isUnit_left hP_unit
  let ιA_eval : MvPolynomial ιA EA →+* LA :=
    (MvPolynomial.aeval (R := EA) vA).toRingHom.codRestrict LA fun p => by
      induction p using MvPolynomial.induction_on with
      | C a =>
        change MvPolynomial.aeval (R := EA) vA (MvPolynomial.C a) ∈ LA
        rw [MvPolynomial.aeval_C]
        exact Subfield.subset_closure (.inl a.2)
      | add p q hp hq => rw [map_add]; exact LA.add_mem hp hq
      | mul_X p i hp =>
        change MvPolynomial.aeval (R := EA) vA (p * MvPolynomial.X i) ∈ LA
        rw [map_mul, MvPolynomial.aeval_X]
        exact LA.mul_mem hp (Subfield.subset_closure (.inr ⟨i, rfl⟩))
  have hιA_inj : Function.Injective ιA_eval := by
    intro p₁ p₂ h
    apply algebraicIndependent_iff_injective_aeval.mp hvA_EA
    exact congrArg Subtype.val h
  have hLA_frac : ∀ z : LA, ∃ p q : MvPolynomial ιA EA, q ≠ 0 ∧ ιA_eval q * z = ιA_eval p := by
    intro z
    have hsub : LA ≤
        { carrier := { w : L | ∃ p q : MvPolynomial ιA EA, q ≠ 0 ∧
            MvPolynomial.aeval vA q * w = MvPolynomial.aeval vA p }
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := by
            rintro a b ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
            refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
            simp only [map_add, map_mul]; linear_combination MvPolynomial.aeval vA q₂ * h₁ + MvPolynomial.aeval vA q₁ * h₂
          neg_mem' := by
            rintro a ⟨p₁, q₁, hq₁, h₁⟩
            exact ⟨-p₁, q₁, hq₁, by simp only [map_neg]; linear_combination -h₁⟩
          mul_mem' := by
            rintro a b ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
            refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
            simp only [map_mul]; linear_combination MvPolynomial.aeval vA q₁ * a * h₂ + MvPolynomial.aeval vA p₂ * h₁
          inv_mem' := by
            rintro a ⟨p₁, q₁, hq₁, h₁⟩
            by_cases ha : a = 0
            · subst ha; exact ⟨0, 1, one_ne_zero, by simp⟩
            · have hp₁ : p₁ ≠ 0 := by
                intro h0; subst h0; simp only [map_zero] at h₁
                have hq₁_ne : MvPolynomial.aeval vA q₁ ≠ 0 := fun h =>
                  hq₁ (algebraicIndependent_iff_injective_aeval.mp hvA_EA (by simpa using h))
                exact mul_ne_zero hq₁_ne ha h₁
              refine ⟨q₁, p₁, hp₁, ?_⟩
              field_simp [ha]
              linear_combination -h₁ } := by
      refine Subfield.closure_le.mpr ?_
      rintro w (hw | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.C ⟨w, hw⟩, 1, one_ne_zero, by simp [MvPolynomial.aeval_C]; rfl⟩
      · exact ⟨MvPolynomial.X i, 1, one_ne_zero, by simp⟩
    rcases hsub z.2 with ⟨p, q, hq, hEq⟩
    exact ⟨p, q, hq, Subtype.ext hEq⟩
  let : Algebra (MvPolynomial ιA EA) LA := ιA_eval.toAlgebra
  have : IsFractionRing (MvPolynomial ιA EA) LA :=
    { map_units := fun s => isUnit_iff_ne_zero.mpr fun h0 => by
        change ιA_eval s.1 = 0 at h0
        exact (mem_nonZeroDivisors_iff_ne_zero.mp s.2) (hιA_inj (by simpa using h0))
      surj := fun z => by
        rcases hLA_frac z with ⟨p, q, hq, hEq⟩
        exact ⟨⟨p, ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq⟩⟩, by
          change z * ιA_eval q = ιA_eval p; rwa [mul_comm]⟩
      exists_of_eq := fun {p₁ p₂} h => ⟨1, by simp [hιA_inj h]⟩ }
  let φ : LA →+* Loc :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ιA EA)) (g := ρ)
      (fun s => hρ_unit s.1 (mem_nonZeroDivisors_iff_ne_zero.mp s.2))
  refine ⟨φ, fun a => ?_, fun i => ?_⟩
  · have h1 : (⟨a.1, Subfield.subset_closure (.inl a.2)⟩ : LA) =
        algebraMap (MvPolynomial ιA EA) LA (MvPolynomial.C a) := by
      apply Subtype.ext
      change a.1 = MvPolynomial.aeval (R := EA) vA (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]; rfl
    rw [h1, IsLocalization.lift_eq]; exact MvPolynomial.eval₂Hom_C fE fv a
  · have h1 : (⟨vA i, Subfield.subset_closure (.inr ⟨i, rfl⟩)⟩ : LA) =
        algebraMap (MvPolynomial ιA EA) LA (MvPolynomial.X i) := by
      apply Subtype.ext
      change vA i = MvPolynomial.aeval (R := EA) vA (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X]
    rw [h1, IsLocalization.lift_eq]; exact MvPolynomial.eval₂Hom_X' fE fv i

/-- Two ring homomorphisms out of `Subfield.closure s` into any commutative ring `R` coincide
whenever they agree on the generating set `s`. -/
private lemma ringHom_eq_of_eq_on_subfield_closure {L R : Type*} [Field L] [CommRing R]
    {s : Set L} {f g : Subfield.closure s →+* R}
    (h : ∀ x (hx : x ∈ s), f ⟨x, Subfield.subset_closure hx⟩ = g ⟨x, Subfield.subset_closure hx⟩) :
    f = g := by
  have hle : Subfield.closure s ≤
      { carrier := { x : L | ∃ hx : x ∈ Subfield.closure s, f ⟨x, hx⟩ = g ⟨x, hx⟩ }
        zero_mem' := ⟨zero_mem _, by
          change f 0 = g 0; rw [map_zero, map_zero]⟩
        one_mem' := ⟨one_mem _, by
          change f 1 = g 1; rw [map_one, map_one]⟩
        add_mem' := by
          rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
          refine ⟨add_mem ha hb, ?_⟩
          change f (⟨a, ha⟩ + ⟨b, hb⟩) = g (⟨a, ha⟩ + ⟨b, hb⟩)
          rw [map_add, map_add, hfa, hfb]
        neg_mem' := by
          rintro a ⟨ha, hfa⟩
          refine ⟨neg_mem ha, ?_⟩
          change f (-⟨a, ha⟩) = g (-⟨a, ha⟩)
          rw [map_neg, map_neg, hfa]
        mul_mem' := by
          rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
          refine ⟨mul_mem ha hb, ?_⟩
          change f (⟨a, ha⟩ * ⟨b, hb⟩) = g (⟨a, ha⟩ * ⟨b, hb⟩)
          rw [map_mul, map_mul, hfa, hfb]
        inv_mem' := by
          rintro a ⟨ha, hfa⟩
          refine ⟨inv_mem ha, ?_⟩
          by_cases ha0 : a = 0
          · subst ha0
            change f (0⁻¹) = g (0⁻¹)
            rw [inv_zero, map_zero, map_zero]
          · let u : Subfield.closure s := ⟨a, ha⟩
            have hu : u ≠ 0 := fun h0 => ha0 (congrArg Subtype.val h0)
            have hmul_f : f u * f u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
            have hmul_g : g u⁻¹ * g u = 1 := by rw [← map_mul, inv_mul_cancel₀ hu, map_one]
            change f u⁻¹ = g u⁻¹
            calc
              f u⁻¹ = 1 * f u⁻¹ := (one_mul _).symm
              _ = (g u⁻¹ * g u) * f u⁻¹ := by rw [hmul_g]
              _ = g u⁻¹ * (f u * f u⁻¹) := by rw [mul_assoc, ← hfa]
              _ = g u⁻¹ * 1 := by rw [hmul_f]
              _ = g u⁻¹ := mul_one _ } :=
    Subfield.closure_le.mpr fun x hx => ⟨Subfield.subset_closure hx, h x hx⟩
  ext ⟨x, hx⟩
  rcases hle hx with ⟨_, hEq⟩
  exact hEq

/-- If `L₁` and `L₂` are integral over a field `K` and `AlgTensor K L₁ L₂` admits a ring-hom
retraction into an integral domain `Loc`, then `AlgTensor K L₁ L₂` is a field. -/
private lemma isField_algTensor_of_retraction
    {K L₁ L₂ Loc : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [Algebra.IsIntegral K L₁] [Algebra.IsIntegral K L₂]
    [CommRing Loc] [IsDomain Loc]
    (Φ : AlgTensor K L₁ L₂ →+* Loc) (Ψ : Loc →+* AlgTensor K L₁ L₂)
    (hLeftInv : ∀ z, Ψ (Φ z) = z) :
    IsField (AlgTensor K L₁ L₂) := by
  have hΦ_inj : Function.Injective Φ := Function.LeftInverse.injective hLeftInv
  have : IsDomain (AlgTensor K L₁ L₂) := hΦ_inj.isDomain Φ
  have : Algebra.IsIntegral K (AlgTensor K L₁ L₂) := by
    refine ⟨fun z => ?_⟩
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have hmul : (a ⊗ₜ[K] b : AlgTensor K L₁ L₂) =
          (Algebra.TensorProduct.includeLeft : L₁ →ₐ[K] AlgTensor K L₁ L₂) a *
          (Algebra.TensorProduct.includeRight : L₂ →ₐ[K] AlgTensor K L₁ L₂) b := by
        change a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : L₂)) * ((1 : L₁) ⊗ₜ[K] b)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hmul]
      exact ((Algebra.IsIntegral.isIntegral (R := K) a).map
          (Algebra.TensorProduct.includeLeft : L₁ →ₐ[K] AlgTensor K L₁ L₂)).mul
        ((Algebra.IsIntegral.isIntegral (R := K) b).map
          (Algebra.TensorProduct.includeRight : L₂ →ₐ[K] AlgTensor K L₁ L₂))
    | add u v hu hv => exact hu.add hv
  exact isField_of_isIntegral_of_isField' (Field.toIsField K)

/-- Moving a scalar across a pure tensor in `AlgTensor K L₁ L₂`. -/
private lemma algTensor_tmul_one_eq_one_tmul
    {K L₁ L₂ : Type*} [CommSemiring K] [CommRing L₁] [CommRing L₂]
    [Algebra K L₁] [Algebra K L₂] (c : K) :
    (algebraMap K L₁ c) ⊗ₜ[K] (1 : L₂) = (1 : L₁) ⊗ₜ[K] (algebraMap K L₂ c) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- If `L₁` and `L₂` are integral over a field `K` and `AlgTensor K L₁ L₂` admits a ring-hom
retraction from an integral domain `Loc` compatible with `φ₁ : L₁ →+* Loc` and `φ₂ : L₂ →+* Loc`,
then `AlgTensor K L₁ L₂` is a field. -/
private lemma isField_algTensor_of_hom_retraction
    {K L₁ L₂ Loc : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [Algebra.IsIntegral K L₁] [Algebra.IsIntegral K L₂]
    [CommRing Loc] [IsDomain Loc]
    (φ₁ : L₁ →+* Loc) (φ₂ : L₂ →+* Loc)
    (hφ_agree : ∀ c : K, φ₁ (algebraMap K L₁ c) = φ₂ (algebraMap K L₂ c))
    (Ψ : Loc →+* AlgTensor K L₁ L₂)
    (hΨ_φ₁ : Ψ.comp φ₁ = (Algebra.TensorProduct.includeLeft : L₁ →ₐ[K] AlgTensor K L₁ L₂).toRingHom)
    (hΨ_φ₂ : Ψ.comp φ₂ = (Algebra.TensorProduct.includeRight : L₂ →ₐ[K] AlgTensor K L₁ L₂).toRingHom) :
    IsField (AlgTensor K L₁ L₂) := by
  let : Algebra K Loc := (φ₁.comp (algebraMap K L₁)).toAlgebra
  let φ₁_alg : L₁ →ₐ[K] Loc := { toRingHom := φ₁, commutes' := fun _ => rfl }
  let φ₂_alg : L₂ →ₐ[K] Loc := { toRingHom := φ₂, commutes' := fun c => (hφ_agree c).symm }
  let Φ : AlgTensor K L₁ L₂ →ₐ[K] Loc :=
    Algebra.TensorProduct.lift φ₁_alg φ₂_alg (fun _ _ => Commute.all _ _)
  have hLeftInv : ∀ z : AlgTensor K L₁ L₂, Ψ (Φ z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      erw [Algebra.TensorProduct.lift_tmul]
      rw [map_mul]
      change (Ψ.comp φ₁) a * (Ψ.comp φ₂) b = a ⊗ₜ[K] b
      rw [hΨ_φ₁, hΨ_φ₂]
      change (a ⊗ₜ[K] (1 : L₂)) * ((1 : L₁) ⊗ₜ[K] b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  exact isField_algTensor_of_retraction Φ.toRingHom Ψ hLeftInv

/-- If `AlgTensor K L₁ L₂` is a field and `i₁ : L₁ →ₐ[K] L`, `i₂ : L₂ →ₐ[K] L`, then any element
in the intersection of the images of `i₁` and `i₂` already comes from `K`. -/
private lemma mem_of_isField_algTensor
    {K L₁ L₂ L : Type*} [Field K] [Field L₁] [Field L₂] [Field L]
    [Algebra K L₁] [Algebra K L₂] [Algebra K L]
    (i₁ : L₁ →ₐ[K] L) (i₂ : L₂ →ₐ[K] L)
    (hField : IsField (AlgTensor K L₁ L₂))
    (a₁ : L₁) (a₂ : L₂) (ha : i₁ a₁ = i₂ a₂) :
    ∃ c : K, algebraMap K L₂ c = a₂ := by
  by_contra hnot
  have hnotspan : a₂ ∉ Submodule.span K ({(1 : L₂)} : Set L₂) := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    exact hnot ⟨c, by rwa [Algebra.smul_def, mul_one] at hc⟩
  let S : Submodule K L₂ := Submodule.span K ({(1 : L₂)} : Set L₂)
  have hq_ne : S.mkQ a₂ ≠ 0 := by
    intro h0
    exact hnotspan ((Submodule.Quotient.mk_eq_zero S).mp h0)
  let b := Module.Free.chooseBasis K (L₂ ⧸ S)
  have hrepr_ne : b.repr (S.mkQ a₂) ≠ 0 := fun h0 => hq_ne (b.repr.injective (by simpa using h0))
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr (S.mkQ a₂) idx ≠ 0 := by
    by_contra! hall
    exact hrepr_ne (Finsupp.ext hall)
  let ℓ : L₂ →ₗ[K] K := (b.coord idx).comp S.mkQ
  have hℓ1 : ℓ 1 = 0 := by
    change b.coord idx (S.mkQ 1) = 0
    have h1 : S.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span rfl)
    rw [h1, map_zero]
  have hℓa : ℓ a₂ ≠ 0 := hidx
  let μ : AlgTensor K L₁ L₂ →ₐ[K] L :=
    Algebra.TensorProduct.lift i₁ i₂ (fun _ _ => Commute.all _ _)
  let : Field (AlgTensor K L₁ L₂) := hField.toField
  have hμ_inj : Function.Injective μ := μ.toRingHom.injective
  let z : AlgTensor K L₁ L₂ := a₁ ⊗ₜ[K] (1 : L₂) - (1 : L₁) ⊗ₜ[K] a₂
  have hμz : μ z = 0 := by
    dsimp only [z]
    rw [map_sub]
    erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    rw [map_one, map_one, mul_one, one_mul, ha, sub_self]
  have hz0 : z = 0 := hμ_inj (by rw [hμz, map_zero])
  let ψ : AlgTensor K L₁ L₂ →ₗ[K] L₁ :=
    (TensorProduct.rid K L₁).toLinearMap ∘ₗ (LinearMap.lTensor L₁ ℓ)
  have hψ0 : ψ z = 0 := by rw [hz0, map_zero]
  have hψz : ψ z = ℓ 1 • a₁ - ℓ a₂ • (1 : L₁) := by
    dsimp only [z]
    rw [map_sub]
    change (TensorProduct.rid K L₁) (a₁ ⊗ₜ[K] ℓ 1) - (TensorProduct.rid K L₁) ((1 : L₁) ⊗ₜ[K] ℓ a₂) = _
    simp only [TensorProduct.rid_tmul]
  rw [hψz, hℓ1, zero_smul, zero_sub, neg_eq_zero, Algebra.smul_def, mul_one] at hψ0
  exact hℓa ((algebraMap K L₁).injective (by simpa using hψ0))

/-- Two-block case (`m = 2`) of Lemma 6.5 over an arbitrary algebraically closed subfield `k₁`. -/
private theorem disjoint_two_block_field_intersection
    {k₁ L : Type*} [Field k₁] [IsAlgClosed k₁] [Field L] [Algebra k₁ L]
    {ι₁ ι₂ : Type*}
    (x : ι₁ → L) (y : ι₂ → L)
    (hIndep : AlgebraicIndependent k₁ (Sum.elim x y))
    (α : L)
    (hα₁ : α ∈ Subfield.closure
      ({ z : L | IsIntegral (IntermediateField.adjoin k₁ (Set.range y)) z } ∪ Set.range x))
    (hα₂ : α ∈ Subfield.closure
      ({ z : L | IsIntegral (IntermediateField.adjoin k₁ (Set.range x)) z } ∪ Set.range y)) :
    α ∈ IntermediateField.adjoin k₁ (Set.range (Sum.elim x y)) := by
  classical
  let F₁ : IntermediateField k₁ L := IntermediateField.adjoin k₁ (Set.range y)
  let F₂ : IntermediateField k₁ L := IntermediateField.adjoin k₁ (Set.range x)
  let E₁ : Subfield L := relAlgClosure F₁.toSubfield
  let E₂ : Subfield L := relAlgClosure F₂.toSubfield
  let K_sub : IntermediateField k₁ L := IntermediateField.adjoin k₁ (Set.range (Sum.elim x y))
  let L₁ : Subfield L := Subfield.closure ((E₁ : Set L) ∪ Set.range x)
  let L₂ : Subfield L := Subfield.closure ((E₂ : Set L) ∪ Set.range y)
  have hF₁_le_E₁ : F₁.toSubfield ≤ E₁ := fun z hz =>
    isIntegral_algebraMap (R := F₁.toSubfield) (A := L) (x := ⟨z, hz⟩)
  have hF₂_le_E₂ : F₂.toSubfield ≤ E₂ := fun z hz =>
    isIntegral_algebraMap (R := F₂.toSubfield) (A := L) (x := ⟨z, hz⟩)
  have hx_K : ∀ i : ι₁, x i ∈ K_sub.toSubfield := fun i =>
    IntermediateField.subset_adjoin k₁ _ ⟨Sum.inl i, rfl⟩
  have hy_K : ∀ j : ι₂, y j ∈ K_sub.toSubfield := fun j =>
    IntermediateField.subset_adjoin k₁ _ ⟨Sum.inr j, rfl⟩
  have hy_E₁ : ∀ j : ι₂, y j ∈ E₁ := fun j =>
    hF₁_le_E₁ (IntermediateField.subset_adjoin k₁ _ ⟨j, rfl⟩)
  have hx_E₂ : ∀ i : ι₁, x i ∈ E₂ := fun i =>
    hF₂_le_E₂ (IntermediateField.subset_adjoin k₁ _ ⟨i, rfl⟩)
  have hK_le_L₁ : K_sub.toSubfield ≤ L₁ := by
    change (IntermediateField.adjoin k₁ _).toSubfield ≤ L₁
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro w (⟨c, rfl⟩ | ⟨i | j, rfl⟩)
    · exact Subfield.subset_closure (.inl (hF₁_le_E₁ (F₁.algebraMap_mem c)))
    · exact Subfield.subset_closure (.inr ⟨i, rfl⟩)
    · exact Subfield.subset_closure (.inl (hy_E₁ j))
  have hK_le_L₂ : K_sub.toSubfield ≤ L₂ := by
    change (IntermediateField.adjoin k₁ _).toSubfield ≤ L₂
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro w (⟨c, rfl⟩ | ⟨i | j, rfl⟩)
    · exact Subfield.subset_closure (.inl (hF₂_le_E₂ (F₂.algebraMap_mem c)))
    · exact Subfield.subset_closure (.inl (hx_E₂ i))
    · exact Subfield.subset_closure (.inr ⟨j, rfl⟩)
  have hF₁_le_K : F₁.toSubfield ≤ K_sub.toSubfield := by
    change (IntermediateField.adjoin k₁ _).toSubfield ≤ K_sub.toSubfield
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro w (⟨c, rfl⟩ | ⟨j, rfl⟩)
    · exact K_sub.algebraMap_mem c
    · exact hy_K j
  have hF₂_le_K : F₂.toSubfield ≤ K_sub.toSubfield := by
    change (IntermediateField.adjoin k₁ _).toSubfield ≤ K_sub.toSubfield
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro w (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact K_sub.algebraMap_mem c
    · exact hx_K i
  -- `L₁` and `L₂` are integral over `K_sub.toSubfield`.
  have hL₁_le_int : L₁ ≤ relAlgClosure K_sub.toSubfield := by
    refine Subfield.closure_le.mpr ?_
    rintro w (hw | ⟨i, rfl⟩)
    · let : Algebra F₁.toSubfield K_sub.toSubfield := (Subfield.inclusion hF₁_le_K).toAlgebra
      have : IsScalarTower F₁.toSubfield K_sub.toSubfield L := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact IsIntegral.tower_top (R := F₁.toSubfield) (A := K_sub.toSubfield) hw
    · exact isIntegral_algebraMap (R := K_sub.toSubfield) (A := L) (x := ⟨x i, hx_K i⟩)
  have hL₂_le_int : L₂ ≤ relAlgClosure K_sub.toSubfield := by
    refine Subfield.closure_le.mpr ?_
    rintro w (hw | ⟨j, rfl⟩)
    · let : Algebra F₂.toSubfield K_sub.toSubfield := (Subfield.inclusion hF₂_le_K).toAlgebra
      have : IsScalarTower F₂.toSubfield K_sub.toSubfield L := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact IsIntegral.tower_top (R := F₂.toSubfield) (A := K_sub.toSubfield) hw
    · exact isIntegral_algebraMap (R := K_sub.toSubfield) (A := L) (x := ⟨y j, hy_K j⟩)
  let : Algebra K_sub.toSubfield L₁ := (Subfield.inclusion hK_le_L₁).toAlgebra
  let : Algebra K_sub.toSubfield L₂ := (Subfield.inclusion hK_le_L₂).toAlgebra
  have : Algebra.IsIntegral K_sub.toSubfield L₁ :=
    ⟨fun z => isIntegral_subfield_of_isIntegral hK_le_L₁ z (hL₁_le_int z.2)⟩
  have : Algebra.IsIntegral K_sub.toSubfield L₂ :=
    ⟨fun z => isIntegral_subfield_of_isIntegral hK_le_L₂ z (hL₂_le_int z.2)⟩
  -- `k₁`-algebra structures on `E₁`, `E₂` and the domain `D = E₁ ⊗[k₁] E₂`.
  let k₁_to_E₁ : k₁ →+* E₁ :=
    (algebraMap k₁ L).codRestrict E₁ fun c => hF₁_le_E₁ (F₁.algebraMap_mem c)
  let k₁_to_E₂ : k₁ →+* E₂ :=
    (algebraMap k₁ L).codRestrict E₂ fun c => hF₂_le_E₂ (F₂.algebraMap_mem c)
  let : Algebra k₁ E₁ := k₁_to_E₁.toAlgebra
  let : Algebra k₁ E₂ := k₁_to_E₂.toAlgebra
  let D := AlgTensor k₁ E₁ E₂
  have : IsDomain D := isDomain_tensorProduct_isAlgClosed_univ k₁ E₁ E₂
  let R := MvPolynomial (ι₁ ⊕ ι₂) k₁
  let evD : R →ₐ[k₁] D :=
    MvPolynomial.aeval (Sum.elim
      (fun i => (1 : E₁) ⊗ₜ[k₁] (⟨x i, hx_E₂ i⟩ : E₂))
      (fun j => (⟨y j, hy_E₁ j⟩ : E₁) ⊗ₜ[k₁] (1 : E₂)))
  -- `evD` is injective because its composition with multiplication `D → L` is `aeval (Sum.elim x y)`.
  have hevD_inj : Function.Injective evD := by
    let e₁L : E₁ →ₐ[k₁] L :=
      { toRingHom := E₁.subtype
        commutes' := fun _ => rfl }
    let e₂L : E₂ →ₐ[k₁] L :=
      { toRingHom := E₂.subtype
        commutes' := fun _ => rfl }
    let mD : D →ₐ[k₁] L := Algebra.TensorProduct.lift e₁L e₂L (fun _ _ => Commute.all _ _)
    have hcomp : mD.comp evD = MvPolynomial.aeval (R := k₁) (Sum.elim x y) := by
      ext (i | j)
      · simp only [AlgHom.comp_apply, evD, MvPolynomial.aeval_X, Sum.elim_inl]
        erw [Algebra.TensorProduct.lift_tmul]
        change (1 : L) * x i = x i; rw [one_mul]
      · simp only [AlgHom.comp_apply, evD, MvPolynomial.aeval_X, Sum.elim_inr]
        erw [Algebra.TensorProduct.lift_tmul]
        change y j * (1 : L) = y j; rw [mul_one]
    have hinj : Function.Injective (mD.comp evD) := by
      rw [hcomp]
      exact algebraicIndependent_iff_injective_aeval.mp hIndep
    exact Function.Injective.of_comp hinj
  let S₀ : Submonoid D := (nonZeroDivisors R).map evD.toRingHom.toMonoidHom
  have hS₀_le : S₀ ≤ nonZeroDivisors D := by
    rintro _ ⟨p, hp, rfl⟩
    have hp_ne : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
    have hne : evD p ≠ 0 := fun h0 => hp_ne (hevD_inj (h0.trans (map_zero evD).symm))
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun d hd => (mul_eq_zero.mp hd).resolve_left hne,
      fun d hd => (mul_eq_zero.mp hd).resolve_right hne⟩
  let Loc := Localization S₀
  have : IsDomain Loc := IsLocalization.isDomain_localization (M := S₀) hS₀_le
  -- Construct `T = L₁ ⊗[K_sub] L₂` and the retraction `Ψ : Loc →+* T`.
  let T := AlgTensor K_sub.toSubfield L₁ L₂
  let k₁_to_K : k₁ →+* K_sub.toSubfield :=
    (algebraMap k₁ L).codRestrict K_sub.toSubfield fun c => K_sub.algebraMap_mem c
  obtain ⟨ψ₀, hψ₀_tmul⟩ : ∃ ψ₀ : D →+* T, ∀ (a : E₁) (b : E₂),
      ψ₀ (a ⊗ₜ[k₁] b) =
        (⟨a.1, Subfield.subset_closure (.inl a.2)⟩ : L₁) ⊗ₜ[K_sub.toSubfield]
        (⟨b.1, Subfield.subset_closure (.inl b.2)⟩ : L₂) := by
    let : Algebra k₁ T := ((algebraMap K_sub.toSubfield T).comp k₁_to_K).toAlgebra
    let e₁T : E₁ →ₐ[k₁] T :=
      { toRingHom := (Algebra.TensorProduct.includeLeft : L₁ →ₐ[K_sub.toSubfield] T).toRingHom.comp
          (Subfield.inclusion (fun z hz => Subfield.subset_closure (.inl hz)))
        commutes' := fun c => by
          change (⟨algebraMap k₁ L c, _⟩ : L₁) ⊗ₜ[K_sub.toSubfield] (1 : L₂) =
            algebraMap K_sub.toSubfield T (k₁_to_K c)
          rfl }
    let e₂T : E₂ →ₐ[k₁] T :=
      { toRingHom := (Algebra.TensorProduct.includeRight : L₂ →ₐ[K_sub.toSubfield] T).toRingHom.comp
          (Subfield.inclusion (fun z hz => Subfield.subset_closure (.inl hz)))
        commutes' := fun c => by
          change (1 : L₁) ⊗ₜ[K_sub.toSubfield] (⟨algebraMap k₁ L c, _⟩ : L₂) =
            algebraMap K_sub.toSubfield T (k₁_to_K c)
          exact (Algebra.TensorProduct.includeRight (R := K_sub.toSubfield) (A := L₁) (B := L₂)).commutes
            (k₁_to_K c) }
    refine ⟨(Algebra.TensorProduct.lift e₁T e₂T (fun _ _ => Commute.all _ _)).toRingHom, fun a b => ?_⟩
    erw [Algebra.TensorProduct.lift_tmul]
    change ((⟨a.1, Subfield.subset_closure (.inl a.2)⟩ : L₁) ⊗ₜ[K_sub.toSubfield] (1 : L₂)) *
      ((1 : L₁) ⊗ₜ[K_sub.toSubfield] (⟨b.1, Subfield.subset_closure (.inl b.2)⟩ : L₂)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hψ₀_evD : ∀ p : R, ∃ hp : MvPolynomial.aeval (Sum.elim x y) p ∈ K_sub.toSubfield,
      ψ₀ (evD p) = algebraMap K_sub.toSubfield T ⟨MvPolynomial.aeval (Sum.elim x y) p, hp⟩ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨by rw [MvPolynomial.aeval_C]; exact K_sub.algebraMap_mem c, ?_⟩
      have h1 : evD (MvPolynomial.C c) = k₁_to_E₁ c ⊗ₜ[k₁] (1 : E₂) := by
        rw [MvPolynomial.aeval_C]; rfl
      rw [h1, hψ₀_tmul]
      change (algebraMap K_sub.toSubfield L₁ (k₁_to_K c)) ⊗ₜ[K_sub.toSubfield] (1 : L₂) = _
      congr 1; apply Subtype.ext; exact (MvPolynomial.aeval_C (Sum.elim x y) c).symm
    | add p q hp hq =>
      rcases hp with ⟨hp_mem, hp_eq⟩
      rcases hq with ⟨hq_mem, hq_eq⟩
      refine ⟨by rw [map_add]; exact add_mem hp_mem hq_mem, ?_⟩
      rw [map_add, map_add, hp_eq, hq_eq, ← map_add]
      congr 1; apply Subtype.ext; exact (map_add _ _ _).symm
    | mul_X p u hp =>
      rcases hp with ⟨hp_mem, hp_eq⟩
      cases u with
      | inl i =>
        refine ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp_mem (hx_K i), ?_⟩
        rw [map_mul, map_mul, hp_eq]
        have hX : ψ₀ (evD (MvPolynomial.X (Sum.inl i))) =
            algebraMap K_sub.toSubfield T ⟨x i, hx_K i⟩ := by
          rw [MvPolynomial.aeval_X, Sum.elim_inl, hψ₀_tmul]
          exact (Algebra.TensorProduct.includeRight (R := K_sub.toSubfield) (A := L₁) (B := L₂)).commutes
            ⟨x i, hx_K i⟩
        rw [hX, ← map_mul]
        congr 1; apply Subtype.ext; simp [map_mul]
      | inr j =>
        refine ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp_mem (hy_K j), ?_⟩
        rw [map_mul, map_mul, hp_eq]
        have hX : ψ₀ (evD (MvPolynomial.X (Sum.inr j))) =
            algebraMap K_sub.toSubfield T ⟨y j, hy_K j⟩ := by
          rw [MvPolynomial.aeval_X, Sum.elim_inr, hψ₀_tmul]
          rfl
        rw [hX, ← map_mul]
        congr 1; apply Subtype.ext; simp [map_mul]
  let Ψ : Loc →+* T :=
    IsLocalization.lift (M := S₀) (g := ψ₀) fun s => by
      rcases s.2 with ⟨p, hp, hpeq⟩
      rw [← hpeq]
      change IsUnit (ψ₀ (evD p))
      rcases hψ₀_evD p with ⟨hmem, hEq⟩
      rw [hEq]
      have hne : (⟨MvPolynomial.aeval (Sum.elim x y) p, hmem⟩ : K_sub.toSubfield) ≠ 0 := by
        intro h0
        have hp0 : p = 0 := algebraicIndependent_iff_injective_aeval.mp hIndep
          (by simpa using congrArg Subtype.val h0)
        exact (mem_nonZeroDivisors_iff_ne_zero.mp (by exact hp)) hp0
      exact (isUnit_iff_ne_zero.mpr hne).map (algebraMap K_sub.toSubfield T)
  -- Construct `φ₁ : L₁ →+* Loc` and `φ₂ : L₂ →+* Loc` via `lift_subfield_to_loc`.
  let fE₁ : E₁ →+* Loc :=
    (algebraMap D Loc).comp (Algebra.TensorProduct.includeLeft : E₁ →ₐ[k₁] D).toRingHom
  let fx : ι₁ → Loc := fun i => algebraMap D Loc ((1 : E₁) ⊗ₜ[k₁] (⟨x i, hx_E₂ i⟩ : E₂))
  have hcompat₁ : ∀ p : MvPolynomial (ι₁ ⊕ ι₂) k₁, p ≠ 0 →
      IsUnit (MvPolynomial.eval₂
        (fE₁.comp ((algebraMap k₁ L).codRestrict E₁ fun c =>
          isIntegral_algebraMap (R := F₁.toSubfield) (x := ⟨algebraMap k₁ L c, F₁.algebraMap_mem c⟩)))
        (Sum.elim fx (fun j => fE₁ ⟨y j,
          isIntegral_algebraMap (R := F₁.toSubfield) (x := ⟨y j, IntermediateField.subset_adjoin k₁ _ ⟨j, rfl⟩⟩)⟩)) p) := by
    intro p hp
    have heq : MvPolynomial.eval₂
        (fE₁.comp ((algebraMap k₁ L).codRestrict E₁ fun c =>
          isIntegral_algebraMap (R := F₁.toSubfield) (x := ⟨algebraMap k₁ L c, F₁.algebraMap_mem c⟩)))
        (Sum.elim fx (fun j => fE₁ ⟨y j,
          isIntegral_algebraMap (R := F₁.toSubfield) (x := ⟨y j, IntermediateField.subset_adjoin k₁ _ ⟨j, rfl⟩⟩)⟩)) p =
        algebraMap D Loc (evD p) := by
      clear hp
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.eval₂_C, MvPolynomial.aeval_C]
        change algebraMap D Loc (k₁_to_E₁ c ⊗ₜ[k₁] (1 : E₂)) = algebraMap D Loc (algebraMap k₁ D c)
        rfl
      | add p q hp' hq' => rw [MvPolynomial.eval₂_add, map_add, map_add, hp', hq']
      | mul_X p u hp' =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, hp', MvPolynomial.aeval_X]
        cases u with
        | inl i => rfl
        | inr j => rfl
    rw [heq]
    exact IsLocalization.map_units (M := S₀) Loc ⟨evD p, ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp, rfl⟩⟩
  obtain ⟨φ₁, hφ₁_E, hφ₁_x⟩ := lift_subfield_to_loc x y hIndep fE₁ fx hcompat₁
  have hIndep_swap : AlgebraicIndependent k₁ (Sum.elim y x) := by
    have h1 := hIndep.comp (Equiv.sumComm ι₂ ι₁) (Equiv.sumComm ι₂ ι₁).injective
    convert h1 using 1
    ext (j | i) <;> rfl
  let fE₂ : E₂ →+* Loc :=
    (algebraMap D Loc).comp (Algebra.TensorProduct.includeRight : E₂ →ₐ[k₁] D).toRingHom
  let fy : ι₂ → Loc := fun j => algebraMap D Loc ((⟨y j, hy_E₁ j⟩ : E₁) ⊗ₜ[k₁] (1 : E₂))
  have hcompat₂ : ∀ q : MvPolynomial (ι₂ ⊕ ι₁) k₁, q ≠ 0 →
      IsUnit (MvPolynomial.eval₂
        (fE₂.comp ((algebraMap k₁ L).codRestrict E₂ fun c =>
          isIntegral_algebraMap (R := F₂.toSubfield) (x := ⟨algebraMap k₁ L c, F₂.algebraMap_mem c⟩)))
        (Sum.elim fy (fun i => fE₂ ⟨x i,
          isIntegral_algebraMap (R := F₂.toSubfield) (x := ⟨x i, IntermediateField.subset_adjoin k₁ _ ⟨i, rfl⟩⟩)⟩)) q) := by
    intro q hq
    let p : R := MvPolynomial.rename (Equiv.sumComm ι₂ ι₁) q
    have hp : p ≠ 0 := fun h0 => hq (MvPolynomial.rename_injective _ (Equiv.sumComm ι₂ ι₁).injective
      (by simpa [p] using h0))
    have heq : MvPolynomial.eval₂
        (fE₂.comp ((algebraMap k₁ L).codRestrict E₂ fun c =>
          isIntegral_algebraMap (R := F₂.toSubfield) (x := ⟨algebraMap k₁ L c, F₂.algebraMap_mem c⟩)))
        (Sum.elim fy (fun i => fE₂ ⟨x i,
          isIntegral_algebraMap (R := F₂.toSubfield) (x := ⟨x i, IntermediateField.subset_adjoin k₁ _ ⟨i, rfl⟩⟩)⟩)) q =
        algebraMap D Loc (evD p) := by
      dsimp only [p]
      clear hq hp
      induction q using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.eval₂_C, MvPolynomial.rename_C, MvPolynomial.aeval_C]
        change algebraMap D Loc ((1 : E₁) ⊗ₜ[k₁] k₁_to_E₂ c) = algebraMap D Loc (algebraMap k₁ D c)
        congr 1
        exact (algTensor_tmul_one_eq_one_tmul (K := k₁) (L₁ := E₁) (L₂ := E₂) c).symm
      | add q₁ q₂ h₁ h₂ =>
        rw [MvPolynomial.eval₂_add, map_add, map_add, map_add, h₁, h₂]
      | mul_X q₁ u h₁ =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, map_mul, h₁,
          MvPolynomial.rename_X, MvPolynomial.aeval_X]
        cases u with
        | inl j => rfl
        | inr i => rfl
    rw [heq]
    exact IsLocalization.map_units (M := S₀) Loc ⟨evD p, ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp, rfl⟩⟩
  obtain ⟨φ₂, hφ₂_E, hφ₂_y⟩ := lift_subfield_to_loc y x hIndep_swap fE₂ fy hcompat₂
  -- `φ₁` and `φ₂` agree on `K_sub.toSubfield`.
  have hφ_agree : φ₁.comp (Subfield.inclusion hK_le_L₁) = φ₂.comp (Subfield.inclusion hK_le_L₂) := by
    have hK_eq : K_sub.toSubfield =
        Subfield.closure (Set.range (algebraMap k₁ L) ∪ Set.range (Sum.elim x y)) :=
      IntermediateField.adjoin_toSubfield k₁ _
    let eK : Subfield.closure (Set.range (algebraMap k₁ L) ∪ Set.range (Sum.elim x y)) ≃+* K_sub.toSubfield :=
      RingEquiv.subfieldCongr hK_eq.symm
    have hcomp : (φ₁.comp (Subfield.inclusion hK_le_L₁)).comp eK.toRingHom =
        (φ₂.comp (Subfield.inclusion hK_le_L₂)).comp eK.toRingHom := by
      refine ringHom_eq_of_eq_on_subfield_closure fun w hw => ?_
      rcases hw with (⟨c, rfl⟩ | ⟨i | j, rfl⟩)
      · change φ₁ ⟨(k₁_to_E₁ c).1, _⟩ = φ₂ ⟨(k₁_to_E₂ c).1, _⟩
        rw [hφ₁_E (k₁_to_E₁ c), hφ₂_E (k₁_to_E₂ c)]
        change algebraMap D Loc (k₁_to_E₁ c ⊗ₜ[k₁] (1 : E₂)) =
          algebraMap D Loc ((1 : E₁) ⊗ₜ[k₁] k₁_to_E₂ c)
        congr 1
        exact algTensor_tmul_one_eq_one_tmul (K := k₁) (L₁ := E₁) (L₂ := E₂) c
      · change φ₁ ⟨x i, _⟩ = φ₂ ⟨(⟨x i, hx_E₂ i⟩ : E₂).1, _⟩
        rw [hφ₁_x i, hφ₂_E ⟨x i, hx_E₂ i⟩]
        rfl
      · change φ₁ ⟨(⟨y j, hy_E₁ j⟩ : E₁).1, _⟩ = φ₂ ⟨y j, _⟩
        rw [hφ₁_E ⟨y j, hy_E₁ j⟩, hφ₂_y j]
        rfl
    ext z
    have := congrArg (fun f : _ →+* Loc => f (eK.symm z)) hcomp
    simpa [RingHom.comp_apply] using this
  -- Check `Ψ ∘ φ₁ = includeLeft` and `Ψ ∘ φ₂ = includeRight`, then deduce `IsField T`.
  have hΨ_φ₁ : Ψ.comp φ₁ = (Algebra.TensorProduct.includeLeft : L₁ →ₐ[K_sub.toSubfield] T).toRingHom := by
    refine ringHom_eq_of_eq_on_subfield_closure fun w hw => ?_
    rcases hw with (hwE | ⟨i, rfl⟩)
    · change Ψ (φ₁ ⟨(⟨w, hwE⟩ : E₁).1, _⟩) = _
      rw [hφ₁_E ⟨w, hwE⟩]
      change Ψ (algebraMap D Loc (⟨w, hwE⟩ ⊗ₜ[k₁] (1 : E₂))) = _
      rw [IsLocalization.lift_eq, hψ₀_tmul]
      rfl
    · change Ψ (φ₁ ⟨x i, _⟩) = _
      rw [hφ₁_x i]
      change Ψ (algebraMap D Loc ((1 : E₁) ⊗ₜ[k₁] ⟨x i, hx_E₂ i⟩)) = _
      rw [IsLocalization.lift_eq, hψ₀_tmul]
      exact (algTensor_tmul_one_eq_one_tmul (K := K_sub.toSubfield) (L₁ := L₁) (L₂ := L₂)
        ⟨x i, hx_K i⟩).symm
  have hΨ_φ₂ : Ψ.comp φ₂ = (Algebra.TensorProduct.includeRight : L₂ →ₐ[K_sub.toSubfield] T).toRingHom := by
    refine ringHom_eq_of_eq_on_subfield_closure fun w hw => ?_
    rcases hw with (hwE | ⟨j, rfl⟩)
    · change Ψ (φ₂ ⟨(⟨w, hwE⟩ : E₂).1, _⟩) = _
      rw [hφ₂_E ⟨w, hwE⟩]
      change Ψ (algebraMap D Loc ((1 : E₁) ⊗ₜ[k₁] ⟨w, hwE⟩)) = _
      rw [IsLocalization.lift_eq, hψ₀_tmul]
      rfl
    · change Ψ (φ₂ ⟨y j, _⟩) = _
      rw [hφ₂_y j]
      change Ψ (algebraMap D Loc (⟨y j, hy_E₁ j⟩ ⊗ₜ[k₁] (1 : E₂))) = _
      rw [IsLocalization.lift_eq, hψ₀_tmul]
      exact algTensor_tmul_one_eq_one_tmul (K := K_sub.toSubfield) (L₁ := L₁) (L₂ := L₂)
        ⟨y j, hy_K j⟩
  have hT_field : IsField T :=
    isField_algTensor_of_hom_retraction φ₁ φ₂ (RingHom.congr_fun hφ_agree) Ψ hΨ_φ₁ hΨ_φ₂
  let i₁ : L₁ →ₐ[K_sub.toSubfield] L := { toRingHom := L₁.subtype, commutes' := fun _ => rfl }
  let i₂ : L₂ →ₐ[K_sub.toSubfield] L := { toRingHom := L₂.subtype, commutes' := fun _ => rfl }
  obtain ⟨c, hc⟩ := mem_of_isField_algTensor i₁ i₂ hT_field ⟨α, hα₁⟩ ⟨α, hα₂⟩ rfl
  have hc_val : (c : L) = α := congrArg Subtype.val hc
  exact hc_val ▸ c.2

/-- Inductive general version of Lemma 6.5 over any algebraically closed field `k₁` inside an
algebraically closed field `L`, for an arbitrary family of index types `ι : Fin m → Type`. -/
private theorem disjoint_block_field_intersection_gen
    {k₁ L : Type*} [Field k₁] [IsAlgClosed k₁] [Field L] [IsAlgClosed L] [Algebra k₁ L]
    {m : ℕ} (hm : 1 ≤ m) (ι : Fin m → Type)
    (v : (Σ r : Fin m, ι r) → L)
    (hv : AlgebraicIndependent k₁ v)
    (α : L)
    (hα : ∀ r : Fin m,
      let F_r : IntermediateField k₁ L :=
        IntermediateField.adjoin k₁
          { x : L | ∃ (r' : Fin m) (j : ι r'), r' ≠ r ∧ x = v ⟨r', j⟩ }
      let algF_r : Set L := { x : L | IsIntegral F_r x }
      let X_r : Set L := { x : L | ∃ j : ι r, x = v ⟨r, j⟩ }
      α ∈ Subfield.closure (algF_r ∪ X_r)) :
    α ∈ IntermediateField.adjoin k₁ (Set.range v) := by
  induction m generalizing k₁ with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hα0 := hα 0
      dsimp only at hα0
      have hF0_eq : IntermediateField.adjoin k₁
          { x : L | ∃ (r' : Fin 1) (j : ι r'), r' ≠ 0 ∧ x = v ⟨r', j⟩ } = ⊥ := by
        have hempty : { x : L | ∃ (r' : Fin 1) (j : ι r'), r' ≠ 0 ∧ x = v ⟨r', j⟩ } = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
          intro r' _ hne; exact hne.1 (Subsingleton.elim r' 0)
        rw [hempty, IntermediateField.adjoin_empty]
      rw [hF0_eq] at hα0
      have hsub : Subfield.closure
          ({ x : L | IsIntegral (⊥ : IntermediateField k₁ L) x } ∪
            { x : L | ∃ j : ι 0, x = v ⟨0, j⟩ }) ≤
          (IntermediateField.adjoin k₁ (Set.range v)).toSubfield := by
        refine Subfield.closure_le.mpr ?_
        rintro x (hx | ⟨j, rfl⟩)
        · have hx_k₁ : IsIntegral k₁ x := by
            rcases hx with ⟨p, hp_monic, hp_eval⟩
            let eBot : (⊥ : IntermediateField k₁ L) ≃ₐ[k₁] k₁ := IntermediateField.botEquiv k₁ L
            refine ⟨p.map eBot.toRingHom, hp_monic.map eBot.toRingHom, ?_⟩
            have hcomp : (algebraMap k₁ L).comp eBot.toRingHom =
                algebraMap (⊥ : IntermediateField k₁ L) L := by
              ext ⟨_, c, rfl⟩
              change algebraMap k₁ L (eBot (algebraMap k₁ (⊥ : IntermediateField k₁ L) c)) = algebraMap k₁ L c
              rw [AlgEquiv.commutes]
              rfl
            rw [Polynomial.eval₂_map, hcomp]
            exact hp_eval
          have hdeg1_deg : (minpoly k₁ x).degree = 1 :=
            IsAlgClosed.degree_eq_one_of_irreducible k₁ (minpoly.irreducible hx_k₁)
          have hdeg1 : (minpoly k₁ x).natDegree = 1 :=
            Polynomial.natDegree_eq_of_degree_eq_some hdeg1_deg
          have hroot : Polynomial.aeval x (minpoly k₁ x) = 0 := minpoly.aeval k₁ x
          have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le
          have hlc : (minpoly k₁ x).coeff 1 = 1 := by
            rw [← hdeg1]; exact (minpoly.monic hx_k₁).leadingCoeff
          rw [hlin, hlc, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_one, one_mul,
            Polynomial.aeval_C] at hroot
          have hx_eq : x = algebraMap k₁ L (-((minpoly k₁ x).coeff 0)) := by
            rw [map_neg]; linear_combination hroot
          rw [hx_eq]
          exact (IntermediateField.adjoin k₁ (Set.range v)).algebraMap_mem _
        · exact IntermediateField.subset_adjoin k₁ _ ⟨⟨0, j⟩, rfl⟩
      exact hsub hα0
    | succ k =>
      -- `m = k + 2 ≥ 2`: merge blocks `0` and `1` over `k₂ = relAlgClosure (k₁(X_{≥2}))`.
      let r₀ : Fin (k + 2) := 0
      let r₁ : Fin (k + 2) := (0 : Fin (k + 1)).succ
      have hr01 : r₀ ≠ r₁ := (Fin.succ_ne_zero 0).symm
      let ι_rest := Σ i : Fin k, ι i.succ.succ
      let v_rest : ι_rest → L := fun p => v ⟨p.1.succ.succ, p.2⟩
      let x₀ : ι r₀ → L := fun j => v ⟨r₀, j⟩
      let x₁ : ι r₁ → L := fun j => v ⟨r₁, j⟩
      let F_rest : IntermediateField k₁ L := IntermediateField.adjoin k₁ (Set.range v_rest)
      let k₂ : Subfield L := relAlgClosure F_rest.toSubfield
      have : IsAlgClosed k₂ := isAlgClosed_relAlgClosure F_rest.toSubfield
      let e_split : (ι r₀ ⊕ ι r₁) ⊕ ι_rest ≃ Σ r : Fin (k + 2), ι r :=
        { toFun := fun z => match z with
            | Sum.inl (Sum.inl j) => ⟨r₀, j⟩
            | Sum.inl (Sum.inr j) => ⟨r₁, j⟩
            | Sum.inr ⟨i, j⟩ => ⟨i.succ.succ, j⟩
          invFun := fun ⟨r, j⟩ =>
            Fin.cases (motive := fun r => ι r → (ι r₀ ⊕ ι r₁) ⊕ ι_rest)
              (fun j => Sum.inl (Sum.inl j))
              (fun r' => Fin.cases (motive := fun r' => ι r'.succ → (ι r₀ ⊕ ι r₁) ⊕ ι_rest)
                (fun j => Sum.inl (Sum.inr j))
                (fun i j => Sum.inr ⟨i, j⟩) r') r j
          left_inv := by
            rintro ((j | j) | ⟨i, j⟩) <;> rfl
          right_inv := by
            rintro ⟨r, j⟩
            revert j
            refine Fin.cases ?_ (fun r' => Fin.cases ?_ (fun i => ?_) r') r
            · intro j; rfl
            · intro j; rfl
            · intro j; rfl }
      have hv_split : AlgebraicIndependent k₁ (Sum.elim (Sum.elim x₀ x₁) v_rest) := by
        have h1 := hv.comp e_split e_split.injective
        convert h1 using 1
        ext ((j | j) | ⟨i, j⟩) <;> rfl
      have hIndep_rest : AlgebraicIndependent F_rest (Sum.elim x₀ x₁) :=
        algebraicIndependent_over_adjoin (Sum.elim x₀ x₁) v_rest hv_split
      have hF_le_k₂ : F_rest.toSubfield ≤ k₂ := fun z hz =>
        isIntegral_algebraMap (R := F_rest.toSubfield) (A := L) (x := ⟨z, hz⟩)
      let : Algebra F_rest k₂ := (Subfield.inclusion hF_le_k₂).toAlgebra
      have : IsScalarTower F_rest k₂ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : Algebra.IsIntegral F_rest k₂ :=
        ⟨fun z => isIntegral_subfield_of_isIntegral hF_le_k₂ z z.2⟩
      have hIndep_k₂ : AlgebraicIndependent k₂ (Sum.elim x₀ x₁) :=
        algebraicIndependent_of_isIntegral hIndep_rest
      -- Apply the two-block lemma over `k₂`!
      have hα_merged : α ∈ IntermediateField.adjoin k₂ (Set.range (Sum.elim x₀ x₁)) := by
        refine disjoint_two_block_field_intersection x₀ x₁ hIndep_k₂ α ?_ ?_
        · have hsub : Subfield.closure
              ({ x : L | IsIntegral (IntermediateField.adjoin k₁
                  { x : L | ∃ (r' : Fin (k + 2)) (j : ι r'), r' ≠ r₀ ∧ x = v ⟨r', j⟩ }) x } ∪
                { x : L | ∃ j : ι r₀, x = v ⟨r₀, j⟩ }) ≤
              Subfield.closure
                ({ z : L | IsIntegral (IntermediateField.adjoin k₂ (Set.range x₁)) z } ∪ Set.range x₀) := by
            refine Subfield.closure_mono (Set.union_subset_union ?_ ?_)
            · intro z hz
              let A₁ := IntermediateField.adjoin k₁
                { x : L | ∃ (r' : Fin (k + 2)) (j : ι r'), r' ≠ r₀ ∧ x = v ⟨r', j⟩ }
              let B₁ := IntermediateField.adjoin k₂ (Set.range x₁)
              have hle : A₁.toSubfield ≤ B₁.toSubfield := by
                change (IntermediateField.adjoin k₁ _).toSubfield ≤ B₁.toSubfield
                rw [IntermediateField.adjoin_toSubfield]
                refine Subfield.closure_le.mpr ?_
                rintro w (⟨c, rfl⟩ | ⟨r', j, hr', rfl⟩)
                · exact B₁.algebraMap_mem ⟨algebraMap k₁ L c, hF_le_k₂ (F_rest.algebraMap_mem c)⟩
                · refine Fin.cases (motive := fun r' => ∀ j : ι r', r' ≠ r₀ → v ⟨r', j⟩ ∈ B₁.toSubfield)
                    (fun _ h => absurd rfl h)
                    (fun r'' => Fin.cases (motive := fun r'' => ∀ j : ι r''.succ, r''.succ ≠ r₀ → v ⟨r''.succ, j⟩ ∈ B₁.toSubfield)
                      (fun j _ => IntermediateField.subset_adjoin k₂ _ ⟨j, rfl⟩)
                      (fun i j _ => B₁.algebraMap_mem
                        ⟨v ⟨i.succ.succ, j⟩, hF_le_k₂ (IntermediateField.subset_adjoin k₁ _ ⟨⟨i, j⟩, rfl⟩)⟩)
                      r'')
                    r' j hr'
              let : Algebra A₁.toSubfield B₁.toSubfield := (Subfield.inclusion hle).toAlgebra
              have : IsScalarTower A₁.toSubfield B₁.toSubfield L := IsScalarTower.of_algebraMap_eq fun _ => rfl
              exact IsIntegral.tower_top (R := A₁.toSubfield) (A := B₁.toSubfield) hz
            · rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩
          exact hsub (hα r₀)
        · have hsub : Subfield.closure
              ({ x : L | IsIntegral (IntermediateField.adjoin k₁
                  { x : L | ∃ (r' : Fin (k + 2)) (j : ι r'), r' ≠ r₁ ∧ x = v ⟨r', j⟩ }) x } ∪
                { x : L | ∃ j : ι r₁, x = v ⟨r₁, j⟩ }) ≤
              Subfield.closure
                ({ z : L | IsIntegral (IntermediateField.adjoin k₂ (Set.range x₀)) z } ∪ Set.range x₁) := by
            refine Subfield.closure_mono (Set.union_subset_union ?_ ?_)
            · intro z hz
              let A₂ := IntermediateField.adjoin k₁
                { x : L | ∃ (r' : Fin (k + 2)) (j : ι r'), r' ≠ r₁ ∧ x = v ⟨r', j⟩ }
              let B₂ := IntermediateField.adjoin k₂ (Set.range x₀)
              have hle : A₂.toSubfield ≤ B₂.toSubfield := by
                change (IntermediateField.adjoin k₁ _).toSubfield ≤ B₂.toSubfield
                rw [IntermediateField.adjoin_toSubfield]
                refine Subfield.closure_le.mpr ?_
                rintro w (⟨c, rfl⟩ | ⟨r', j, hr', rfl⟩)
                · exact B₂.algebraMap_mem ⟨algebraMap k₁ L c, hF_le_k₂ (F_rest.algebraMap_mem c)⟩
                · refine Fin.cases (motive := fun r' => ∀ j : ι r', r' ≠ r₁ → v ⟨r', j⟩ ∈ B₂.toSubfield)
                    (fun j _ => IntermediateField.subset_adjoin k₂ _ ⟨j, rfl⟩)
                    (fun r'' => Fin.cases (motive := fun r'' => ∀ j : ι r''.succ, r''.succ ≠ r₁ → v ⟨r''.succ, j⟩ ∈ B₂.toSubfield)
                      (fun _ h => absurd rfl h)
                      (fun i j _ => B₂.algebraMap_mem
                        ⟨v ⟨i.succ.succ, j⟩, hF_le_k₂ (IntermediateField.subset_adjoin k₁ _ ⟨⟨i, j⟩, rfl⟩)⟩)
                      r'')
                    r' j hr'
              let : Algebra A₂.toSubfield B₂.toSubfield := (Subfield.inclusion hle).toAlgebra
              have : IsScalarTower A₂.toSubfield B₂.toSubfield L := IsScalarTower.of_algebraMap_eq fun _ => rfl
              exact IsIntegral.tower_top (R := A₂.toSubfield) (A := B₂.toSubfield) hz
            · rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩
          exact hsub (hα r₁)
      -- Merge blocks `0` and `1` into block `0` of `Fin (k + 1)` using `Fin.cases`!
      let ι' : Fin (k + 1) → Type := Fin.cases (ι r₀ ⊕ ι r₁) (fun i : Fin k => ι i.succ.succ)
      let e_merge : (Σ r : Fin (k + 1), ι' r) ≃ (Σ r : Fin (k + 2), ι r) :=
        { toFun := fun ⟨r, j⟩ =>
            Fin.cases (motive := fun r => ι' r → Σ r : Fin (k + 2), ι r)
              (fun u => Sum.elim (fun j => ⟨r₀, j⟩) (fun j => ⟨r₁, j⟩) u)
              (fun i j => ⟨i.succ.succ, j⟩) r j
          invFun := fun ⟨r, j⟩ =>
            Fin.cases (motive := fun r => ι r → Σ r : Fin (k + 1), ι' r)
              (fun j => ⟨0, Sum.inl j⟩)
              (fun r' => Fin.cases (motive := fun r' => ι r'.succ → Σ r : Fin (k + 1), ι' r)
                (fun j => ⟨0, Sum.inr j⟩)
                (fun i j => ⟨i.succ, j⟩) r') r j
          left_inv := by
            rintro ⟨r, j⟩
            induction r using Fin.cases with
            | zero => cases j <;> rfl
            | succ i => rfl
          right_inv := by
            rintro ⟨r, j⟩
            induction r using Fin.cases with
            | zero => rfl
            | succ r' =>
              induction r' using Fin.cases with
              | zero => rfl
              | succ i => rfl }
      let v' : (Σ r : Fin (k + 1), ι' r) → L := v ∘ e_merge
      have hv' : AlgebraicIndependent k₁ v' := hv.comp e_merge e_merge.injective
      have hrange : Set.range v' = Set.range v := by
        ext x; simp [v', e_merge.surjective.range_comp]
      rw [← hrange]
      refine ih (Nat.succ_pos k) ι' v' hv' ?_
      intro r
      refine Fin.cases (motive := fun r =>
        let F_r := IntermediateField.adjoin k₁
          { x : L | ∃ (r' : Fin (k + 1)) (j : ι' r'), r' ≠ r ∧ x = v' ⟨r', j⟩ }
        let algF_r := { x : L | IsIntegral F_r x }
        let X_r := { x : L | ∃ j : ι' r, x = v' ⟨r, j⟩ }
        α ∈ Subfield.closure (algF_r ∪ X_r)) ?_ (fun i => ?_) r
      · -- Block `0`: `F'_0 = F_rest` and `X'_0 = X_0 ∪ X_1`.
        dsimp only
        have hF_eq : IntermediateField.adjoin k₁
            { x : L | ∃ (r' : Fin (k + 1)) (j : ι' r'), r' ≠ 0 ∧ x = v' ⟨r', j⟩ } = F_rest := by
          congr 1; ext x
          simp only [Set.mem_ofPred_eq, Set.mem_range]
          constructor
          · rintro ⟨r', j, hr'ne, rfl⟩
            refine Fin.cases (motive := fun r' => ∀ j : ι' r', r' ≠ 0 → ∃ y : ι_rest, v_rest y = v' ⟨r', j⟩)
              (fun _ h => absurd rfl h)
              (fun i j _ => ⟨⟨i, j⟩, rfl⟩) r' j hr'ne
          · rintro ⟨⟨i, j⟩, rfl⟩
            exact ⟨i.succ, j, Fin.succ_ne_zero i, rfl⟩
        rw [hF_eq]
        have hsub : (IntermediateField.adjoin k₂ (Set.range (Sum.elim x₀ x₁))).toSubfield ≤
            Subfield.closure ({ x : L | IsIntegral F_rest x } ∪
              { x : L | ∃ j : ι' 0, x = v' ⟨0, j⟩ }) := by
          rw [IntermediateField.adjoin_toSubfield]
          refine Subfield.closure_le.mpr ?_
          rintro w (⟨c, rfl⟩ | ⟨u, rfl⟩)
          · exact Subfield.subset_closure (.inl c.2)
          · cases u with
            | inl j => exact Subfield.subset_closure (.inr ⟨Sum.inl j, rfl⟩)
            | inr j => exact Subfield.subset_closure (.inr ⟨Sum.inr j, rfl⟩)
        exact hsub hα_merged
      · -- Block `i.succ`: matches block `i.succ.succ` of `Fin (k + 2)`.
        dsimp only
        have hF_eq : IntermediateField.adjoin k₁
            { x : L | ∃ (r' : Fin (k + 1)) (j : ι' r'), r' ≠ i.succ ∧ x = v' ⟨r', j⟩ } =
            IntermediateField.adjoin k₁
            { x : L | ∃ (r' : Fin (k + 2)) (j : ι r'), r' ≠ i.succ.succ ∧ x = v ⟨r', j⟩ } := by
          congr 1; ext x
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨r', j, hr'ne, rfl⟩
            refine Fin.cases (motive := fun r' => ∀ j : ι' r', r' ≠ i.succ →
                ∃ (r'' : Fin (k + 2)) (j'' : ι r''), r'' ≠ i.succ.succ ∧ v' ⟨r', j⟩ = v ⟨r'', j''⟩)
              (fun u _ => match u with
                | Sum.inl j => ⟨r₀, j, (Fin.succ_ne_zero _).symm, rfl⟩
                | Sum.inr j => ⟨r₁, j, fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h).symm, rfl⟩)
              (fun i' j hne => ⟨i'.succ.succ, j,
                fun h => hne (congrArg Fin.succ (Fin.succ_injective _ (Fin.succ_injective _ h))), rfl⟩)
              r' j hr'ne
          · rintro ⟨r', j, hr'ne, rfl⟩
            refine Fin.cases (motive := fun r' => ∀ j : ι r', r' ≠ i.succ.succ →
                ∃ (r'' : Fin (k + 1)) (j'' : ι' r''), r'' ≠ i.succ ∧ v ⟨r', j⟩ = v' ⟨r'', j''⟩)
              (fun j _ => ⟨0, Sum.inl j, (Fin.succ_ne_zero i).symm, rfl⟩)
              (fun r'' => Fin.cases (motive := fun r'' => ∀ j : ι r''.succ, r''.succ ≠ i.succ.succ →
                  ∃ (r''' : Fin (k + 1)) (j''' : ι' r'''), r''' ≠ i.succ ∧ v ⟨r''.succ, j⟩ = v' ⟨r''', j'''⟩)
                (fun j _ => ⟨0, Sum.inr j, (Fin.succ_ne_zero i).symm, rfl⟩)
                (fun i' j hne => ⟨i'.succ, j,
                  fun h => hne (congrArg Fin.succ h), rfl⟩) r'')
              r' j hr'ne
        have hX_eq : { x : L | ∃ j : ι' i.succ, x = v' ⟨i.succ, j⟩ } =
            { x : L | ∃ j : ι i.succ.succ, x = v ⟨i.succ.succ, j⟩ } := rfl
        rw [hF_eq, hX_eq]
        exact hα i.succ.succ

/-- **Lemma 6.5 (Disjoint-Block Algebraic Field Intersection)**: Inside `AlgebraicClosure K` of
`K = Frac(k₀[X₁, ..., X_m])` over an algebraically closed field `k₀` of characteristic zero, the
intersection of the algebraic-closure-augmented single-block rational function fields
`⋂_{r : Fin m} \overline{F_r}(X_r)` equals `K`. Here stated directly via polynomial coefficients:
an element `α ∈ AlgebraicClosure (FractionRing (MvPolynomial (Σ r : Fin m, Fin (sz r)) k₀))`
that lies in the subfield generated by `X_r` over the algebraic closure of `k₀(X_{≠ r})` for every
`r : Fin m` already lies in `FractionRing (MvPolynomial (Σ r : Fin m, Fin (sz r)) k₀)`. -/
theorem disjoint_block_field_intersection {k₀ : Type} [Field k₀] [CharZero k₀] [IsAlgClosed k₀]
    {m : ℕ} (hm : 1 ≤ m) (sz : Fin m → ℕ)
    (α : AlgebraicClosure (FractionRing (MvPolynomial (Σ r : Fin m, Fin (sz r)) k₀)))
    (hα : ∀ r : Fin m,
      let R := MvPolynomial (Σ r : Fin m, Fin (sz r)) k₀
      let K := FractionRing R
      let L := AlgebraicClosure K
      let F_r : IntermediateField k₀ L :=
        IntermediateField.adjoin k₀
          { x : L | ∃ (r' : Fin m) (j : Fin (sz r')), r' ≠ r ∧
            x = algebraMap K L (algebraMap R K (MvPolynomial.X ⟨r', j⟩)) }
      let algF_r : Set L := { x : L | IsIntegral F_r x }
      let X_r : Set L :=
        { x : L | ∃ j : Fin (sz r), x = algebraMap K L (algebraMap R K (MvPolynomial.X ⟨r, j⟩)) }
      α ∈ Subfield.closure (algF_r ∪ X_r)) :
    ∃ q : FractionRing (MvPolynomial (Σ r : Fin m, Fin (sz r)) k₀),
      algebraMap _ _ q = α := by
  let R := MvPolynomial (Σ r : Fin m, Fin (sz r)) k₀
  let K := FractionRing R
  let L := AlgebraicClosure K
  let v : (Σ r : Fin m, Fin (sz r)) → L :=
    fun p => algebraMap K L (algebraMap R K (MvPolynomial.X p))
  have hv : AlgebraicIndependent k₀ v := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : (MvPolynomial.aeval (R := k₀) v).toRingHom =
        (algebraMap K L).comp (algebraMap R K) := by
      ext c
      · simp [IsScalarTower.algebraMap_apply k₀ R K, IsScalarTower.algebraMap_apply k₀ K L]
        rfl
      · simp [v]
    have hinj : Function.Injective ((MvPolynomial.aeval (R := k₀) v).toRingHom) := by
      rw [hcomp]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
    exact hinj
  have hα_mem : α ∈ IntermediateField.adjoin k₀ (Set.range v) :=
    disjoint_block_field_intersection_gen hm (fun r => Fin (sz r)) v hv α hα
  have hsub : (IntermediateField.adjoin k₀ (Set.range v)).toSubfield ≤ (algebraMap K L).fieldRange := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨algebraMap k₀ K c, (IsScalarTower.algebraMap_apply k₀ K L c).symm⟩
    · exact ⟨algebraMap R K (MvPolynomial.X p), rfl⟩
  exact hsub hα_mem

end Depth4RankBound
