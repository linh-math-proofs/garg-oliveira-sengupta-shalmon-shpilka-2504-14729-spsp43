module

public import Defs
public import Common
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# CubicBertini: Elementary Hyperplane Bertini for Irreducible Homogeneous Cubics

Formalizes `cubic_hyperplane_bertini_impl`: over an algebraically closed characteristic-zero
field `E`, if `F ∈ E[v_0, ..., v_{n'}]` (`n' ≥ 3`) is an irreducible homogeneous cubic, then
its restriction `F_t` to the generic hyperplane `v_{n'} = ∑_{j < n'} t_j v_j` remains
absolutely irreducible over `E(t_0, ..., t_{n'-1})`.

## Structure
1. **Derivation Extension** (ported from `PaperLib.AlgebraicGeometry.Singularity.AlgebraicThomSard`):
   dual-number bridge (`TrivSqZeroExt`), localization/fraction-ring extension, and algebraic
   field-extension lift across finite sets in `AlgebraicClosure (FractionRing E[t])`.
2. **Uniqueness, Commutativity & Constant Field**: unique extension of derivations in
   characteristic zero, Schwarz commutativity `[D_k, D_m] = 0`, and `{x ∈ L | ∀ k, D_k x = 0} = E`.
3. **Linear Substitution & Homogeneous Cubic Factorization**: `L ∣ Q ↔ σ_L Q = 0`, primality of
   linear forms, and extraction of `F_t = L^a * R` with `a ∈ {1, 2, 3}`, `L ∤ R`.
4. **Unified ODE Endgame & Assembly**: coefficientwise derivations `D_k` on `L[v]`, the PDE
   `v_m D_k(F_t) = v_k D_m(F_t)`, Schwarz ODE `D_{i₀} λ = λ²`, and pullback of the linear factor
   to `E[v_0, ..., v_{n'}]`.
-/

@[expose] public section

namespace Depth4RankBound

open scoped Polynomial IntermediateField

/-! ## Section 1: Derivation Extension (via `TrivSqZeroExt`) -/

section DerivationExtension

private noncomputable def derivToTrivSqZeroExt {K A B : Type*} [CommRing K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (D : Derivation K A B) : A →ₐ[K] TrivSqZeroExt B B where
  toFun a := TrivSqZeroExt.inl (algebraMap A B a) + TrivSqZeroExt.inr (D a)
  map_one' := by simp
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [map_mul, D.leibniz, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, smul_eq_mul, Algebra.smul_def,
        op_smul_eq_mul]
      ring
  map_zero' := by simp
  map_add' a b := by apply TrivSqZeroExt.ext <;> simp
  commutes' r := by
    rw [TrivSqZeroExt.algebraMap_eq_inl', ← IsScalarTower.algebraMap_apply K A B]
    simp

private theorem fst_derivToTrivSqZeroExt {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (D : Derivation K A B) (a : A) :
    (derivToTrivSqZeroExt D a).fst = algebraMap A B a := by
  simp [derivToTrivSqZeroExt]

private theorem snd_derivToTrivSqZeroExt {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (D : Derivation K A B) (a : A) :
    (derivToTrivSqZeroExt D a).snd = D a := by
  simp [derivToTrivSqZeroExt]

private noncomputable def derivOfTrivSqZeroExt {K A B : Type*} [CommRing K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (f : A →ₐ[K] TrivSqZeroExt B B)
    (hf : ∀ a, (f a).fst = algebraMap A B a) : Derivation K A B where
  toFun a := (f a).snd
  map_add' a b := by simp
  map_smul' r a := by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl',
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero,
      RingHom.id_apply, smul_eq_mul, Algebra.smul_def]
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change (f (a * b)).snd = a • (f b).snd + b • (f a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hf a, hf b]
    simp only [smul_eq_mul, op_smul_eq_mul, Algebra.smul_def]
    ring

private theorem derivOfTrivSqZeroExt_apply {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (f : A →ₐ[K] TrivSqZeroExt B B)
    (hf : ∀ a, (f a).fst = algebraMap A B a) (a : A) :
    derivOfTrivSqZeroExt f hf a = (f a).snd := rfl

private noncomputable def extendLocalization {K A S B : Type*} [CommRing K] [CommRing A]
    [CommRing S] [CommRing B] [Algebra K A] [Algebra K S] [Algebra K B] [Algebra A S] [Algebra A B]
    [Algebra S B] [IsScalarTower K A S] [IsScalarTower K A B] [IsScalarTower K S B]
    [IsScalarTower A S B]
    (M : Submonoid A) [IsLocalization M S]
    (hM : ∀ y : M, IsUnit (algebraMap A B y)) (D : Derivation K A B) : Derivation K S B :=
  derivOfTrivSqZeroExt
    (IsLocalization.liftAlgHom (M := M) (f := derivToTrivSqZeroExt D) fun y ↦ by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_derivToTrivSqZeroExt]; exact hM y)
    fun s ↦ by
      obtain ⟨a, y, rfl⟩ := IsLocalization.exists_mk'_eq M s
      let φ : S →ₐ[K] TrivSqZeroExt B B :=
        IsLocalization.liftAlgHom (M := M) (f := derivToTrivSqZeroExt D) fun y ↦ by
          rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_derivToTrivSqZeroExt]; exact hM y
      have hmul : (φ (IsLocalization.mk' S a y * algebraMap A S y)).fst =
          (φ (IsLocalization.mk' S a y) * φ (algebraMap A S y)).fst :=
        congr_arg TrivSqZeroExt.fst (map_mul φ (IsLocalization.mk' S a y) (algebraMap A S y))
      rw [IsLocalization.mk'_spec S a y, TrivSqZeroExt.fst_mul] at hmul
      have hφa : (φ (algebraMap A S a)).fst = algebraMap A B a := by
        simp [φ, fst_derivToTrivSqZeroExt]
      have hφy : (φ (algebraMap A S y)).fst = algebraMap A B y := by
        simp [φ, fst_derivToTrivSqZeroExt]
      rw [hφa, hφy] at hmul
      have hmul' : algebraMap S B (IsLocalization.mk' S a y) * algebraMap A B y =
          algebraMap A B a := by
        rw [IsScalarTower.algebraMap_apply A S B, ← map_mul, IsLocalization.mk'_spec S a y,
          ← IsScalarTower.algebraMap_apply A S B]
      exact (hM y).mul_right_cancel (hmul.symm.trans hmul'.symm)

private theorem extendLocalization_algebraMap {K A S B : Type*} [CommRing K] [CommRing A]
    [CommRing S] [CommRing B] [Algebra K A] [Algebra K S] [Algebra K B] [Algebra A S] [Algebra A B]
    [Algebra S B] [IsScalarTower K A S] [IsScalarTower K A B] [IsScalarTower K S B]
    [IsScalarTower A S B]
    (M : Submonoid A) [IsLocalization M S]
    (hM : ∀ y : M, IsUnit (algebraMap A B y)) (D : Derivation K A B) (a : A) :
    extendLocalization M hM D (algebraMap A S a) = D a := by
  rw [extendLocalization, derivOfTrivSqZeroExt_apply, IsLocalization.liftAlgHom_apply,
    IsLocalization.lift_eq]
  exact snd_derivToTrivSqZeroExt D a

/-- Extend a `K`-derivation `D : Derivation K A A` on a commutative ring `A` to `FractionRing A`. -/
private noncomputable def extendFractionRing {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (D : Derivation K A A) : Derivation K (FractionRing A) (FractionRing A) :=
  extendLocalization (nonZeroDivisors A) (fun y ↦ IsLocalization.map_units (FractionRing A) y)
    ((Algebra.linearMap A (FractionRing A)).compDer D)

private theorem extendFractionRing_algebraMap {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (D : Derivation K A A) (a : A) :
    extendFractionRing D (algebraMap A (FractionRing A) a) =
      algebraMap A (FractionRing A) (D a) := by
  rw [extendFractionRing, extendLocalization_algebraMap]; rfl

/-- Extend a `K`-derivation `D : Derivation K F F` across a simple algebraic field extension
`F⟮α⟯ / F` in characteristic zero. -/
private theorem exists_extend_adjoin_simple_alg {K F L : Type*} [Field K] [CharZero K] [Field F]
    [Field L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    (D : Derivation K F F) (α : L) (halg : IsIntegral F α) :
    ∃ D' : Derivation K F⟮α⟯ F⟮α⟯,
      ∀ x : F, D' (algebraMap F F⟮α⟯ x) = algebraMap F F⟮α⟯ (D x) := by
  let D_F : Derivation K F F⟮α⟯ := (Algebra.linearMap F F⟮α⟯).compDer D
  let g_F : F →ₐ[K] TrivSqZeroExt F⟮α⟯ F⟮α⟯ := derivToTrivSqZeroExt D_F
  let α_gen : F⟮α⟯ := IntermediateField.AdjoinSimple.gen F α
  have hfst_g : ∀ c : F, (g_F c).fst = algebraMap F F⟮α⟯ c :=
    fun c ↦ fst_derivToTrivSqZeroExt D_F c
  have hsnd_g : ∀ c : F, (g_F c).snd = algebraMap F F⟮α⟯ (D c) :=
    fun c ↦ snd_derivToTrivSqZeroExt D_F c
  have hfst_eval : ∀ (β : F⟮α⟯) (p : F[X]),
      (Polynomial.eval₂AlgHom g_F (TrivSqZeroExt.inl α_gen + TrivSqZeroExt.inr β)
        (fun _ ↦ Commute.all _ _) p).fst = Polynomial.aeval α_gen p := by
    intro β p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, TrivSqZeroExt.fst_add, hp, hq, map_add]
    | monomial n c =>
      rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_monomial, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, Polynomial.aeval_monomial]
      exact congrArg (· * α_gen ^ n) (hfst_g c)
  have hsnd_eval : ∀ (β : F⟮α⟯) (p : F[X]),
      (Polynomial.eval₂AlgHom g_F (TrivSqZeroExt.inl α_gen + TrivSqZeroExt.inr β)
        (fun _ ↦ Commute.all _ _) p).snd =
        Polynomial.aeval α_gen (p.sum fun n c ↦ Polynomial.monomial n (D c)) +
          Polynomial.aeval α_gen p.derivative * β := by
    intro β p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, TrivSqZeroExt.snd_add, hp, hq, Polynomial.derivative_add, map_add, add_mul,
        Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add]),
        map_add]
      ring
    | monomial n c =>
      rw [Polynomial.sum_monomial_index _ _ (by simp)]
      have hpow : ∀ k : ℕ,
          (TrivSqZeroExt.inl α_gen + TrivSqZeroExt.inr β) ^ k =
            TrivSqZeroExt.inl (α_gen ^ k) +
              TrivSqZeroExt.inr ((k : F⟮α⟯) * α_gen ^ (k - 1) * β) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih]
          apply TrivSqZeroExt.ext
          · simp [pow_succ]
          · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
              TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, op_smul_eq_mul]
            cases k with
            | zero => simp
            | succ k => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring
      rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_monomial, hpow, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        smul_eq_mul, op_smul_eq_mul, Polynomial.aeval_monomial, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial]
      change (g_F c).fst * ((n : F⟮α⟯) * α_gen ^ (n - 1) * β) + (g_F c).snd * α_gen ^ n =
        algebraMap F F⟮α⟯ (D c) * α_gen ^ n +
          algebraMap F F⟮α⟯ (c * (n : F)) * α_gen ^ (n - 1) * β
      rw [hfst_g c, hsnd_g c, map_mul]
      have hn : algebraMap F F⟮α⟯ (n : F) = (n : F⟮α⟯) :=
        _root_.map_natCast (algebraMap F F⟮α⟯) n
      rw [hn]
      ring
  let q : F[X] := minpoly F α
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hq_sep : q.Separable := (minpoly.irreducible halg).separable
  have hq_gen : Polynomial.aeval α_gen q = 0 := IntermediateField.aeval_gen_minpoly F α
  have hq_deriv_ne : Polynomial.aeval α_gen q.derivative ≠ 0 :=
    hq_sep.aeval_derivative_ne_zero hq_gen
  let β : F⟮α⟯ := -(Polynomial.aeval α_gen (q.sum fun n c ↦ Polynomial.monomial n (D c))) /
    Polynomial.aeval α_gen q.derivative
  let ψ_poly : F[X] →ₐ[K] TrivSqZeroExt F⟮α⟯ F⟮α⟯ :=
    Polynomial.eval₂AlgHom g_F (TrivSqZeroExt.inl α_gen + TrivSqZeroExt.inr β)
      (fun _ ↦ Commute.all _ _)
  have hψ_q : ψ_poly q = 0 := by
    apply TrivSqZeroExt.ext
    · rw [hfst_eval, hq_gen, TrivSqZeroExt.fst_zero]
    · rw [hsnd_eval, TrivSqZeroExt.snd_zero]; dsimp only [β]; field_simp [hq_deriv_ne]; ring
  let ψ_adjoin : AdjoinRoot q →ₐ[K] TrivSqZeroExt F⟮α⟯ F⟮α⟯ :=
    Ideal.Quotient.liftₐ (Ideal.span {q}) ψ_poly fun f hf ↦ by
      rcases Ideal.mem_span_singleton.mp hf with ⟨r, rfl⟩; rw [map_mul, hψ_q, zero_mul]
  let e : AdjoinRoot q ≃ₐ[F] F⟮α⟯ := IntermediateField.adjoinRootEquivAdjoin F halg
  let φ : F⟮α⟯ →ₐ[K] TrivSqZeroExt F⟮α⟯ F⟮α⟯ :=
    ψ_adjoin.comp (e.symm.toAlgHom.restrictScalars K)
  have hφ_fst : ∀ z : F⟮α⟯, (φ z).fst = z := by
    intro z
    obtain ⟨r, rfl⟩ := e.surjective z
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
    have hcomp : φ (e (AdjoinRoot.mk q p)) = ψ_poly p := by
      change ψ_adjoin (e.symm (e (AdjoinRoot.mk q p))) = ψ_poly p
      rw [e.symm_apply_apply]; rfl
    have he : ∀ f : F[X], e (AdjoinRoot.mk q f) = Polynomial.aeval α_gen f := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
          AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X]
        have hC : e (AdjoinRoot.of q c) = algebraMap F F⟮α⟯ c := e.commutes c
        rw [hC, IntermediateField.adjoinRootEquivAdjoin_apply_root]
    rw [hcomp, he p]; exact hfst_eval β p
  refine ⟨derivOfTrivSqZeroExt φ hφ_fst, fun x ↦ ?_⟩
  have hmap : e.symm (algebraMap F F⟮α⟯ x) = AdjoinRoot.of q x := by
    rw [AlgEquiv.symm_apply_eq]; exact (e.commutes x).symm
  have hval : φ (algebraMap F F⟮α⟯ x) = ψ_poly (Polynomial.C x) := by
    change ψ_adjoin (e.symm (algebraMap F F⟮α⟯ x)) = ψ_poly (Polynomial.C x)
    rw [hmap]; rfl
  rw [derivOfTrivSqZeroExt_apply, hval, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C]
  exact hsnd_g x

/-- Transport a `K`-derivation along a `K`-algebra equivalence `e : A ≃ₐ[K] B`. -/
private noncomputable def transportDeriv {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (D : Derivation K A A) : Derivation K B B where
  toFun b := e (D (e.symm b))
  map_add' b₁ b₂ := by simp
  map_smul' r b := by simp
  map_one_eq_zero' := by simp
  leibniz' b₁ b₂ := by
    change e (D (e.symm (b₁ * b₂))) = b₁ • e (D (e.symm b₂)) + b₂ • e (D (e.symm b₁))
    simp only [map_mul, D.leibniz, map_add, smul_eq_mul, AlgEquiv.apply_symm_apply]

/-- Given a finite set `S` of elements in an algebraic extension `Kbar / K₀` (with `CharZero E` and
`E → K₀ → Kbar`), there is an intermediate field `L : IntermediateField K₀ Kbar` containing `S` to
which every `E`-derivation on `K₀` extends. -/
private theorem exists_intermediateField_extend_derivs {E K₀ Kbar : Type*}
    [Field E] [CharZero E] [Field K₀] [Field Kbar]
    [Algebra E K₀] [Algebra E Kbar] [Algebra K₀ Kbar] [IsScalarTower E K₀ Kbar]
    [Algebra.IsIntegral K₀ Kbar] (S : Finset Kbar) :
    ∃ L : IntermediateField K₀ Kbar,
      (∀ x ∈ S, x ∈ L) ∧
      (∀ D : Derivation E K₀ K₀, ∃ D' : Derivation E L L,
        ∀ c : K₀, D' (algebraMap K₀ L c) = algebraMap K₀ L (D c)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⊥, fun _ h ↦ absurd h (Finset.notMem_empty _), fun D ↦ ?_⟩
    let e : K₀ ≃ₐ[E] (⊥ : IntermediateField K₀ Kbar) :=
      (IntermediateField.botEquiv K₀ Kbar).symm.restrictScalars E
    refine ⟨transportDeriv e D, fun c ↦ ?_⟩
    change e (D (e.symm (e c))) = e (D c)
    rw [e.symm_apply_apply]
  | @insert α s _ ih =>
    rcases ih with ⟨L, hS, hExt⟩
    let L' : IntermediateField K₀ Kbar :=
      (IntermediateField.adjoin L ({α} : Set Kbar)).restrictScalars K₀
    have hL_le : L ≤ L' := fun x hx ↦
      IntermediateField.algebraMap_mem (IntermediateField.adjoin L ({α} : Set Kbar)) ⟨x, hx⟩
    have hα_mem : α ∈ L' :=
      IntermediateField.mem_adjoin_simple_self L α
    refine ⟨L', fun x hx ↦ ?_, fun D ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hα_mem
      · exact hL_le (hS x hx')
    · rcases hExt D with ⟨D_L, hD_L⟩
      have halg : IsIntegral L α :=
        IsIntegral.tower_top (Algebra.IsIntegral.isIntegral (R := K₀) α)
      have : IsScalarTower E L Kbar := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
      rcases exists_extend_adjoin_simple_alg (K := E) (F := L) (L := Kbar) D_L α halg with
        ⟨D_adj, hD_adj⟩
      let e : L⟮α⟯ ≃ₐ[E] L' :=
        { toFun := fun z ↦ ⟨z.1, z.2⟩
          invFun := fun z ↦ ⟨z.1, z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun r ↦ by
            apply Subtype.ext
            change algebraMap E Kbar r = algebraMap E Kbar r
            rfl }
      refine ⟨transportDeriv e D_adj, fun c ↦ ?_⟩
      have hc1 : e.symm (algebraMap K₀ L' c) = algebraMap L L⟮α⟯ (algebraMap K₀ L c) := by
        apply Subtype.ext
        change algebraMap K₀ Kbar c = algebraMap K₀ Kbar c
        rfl
      change e (D_adj (e.symm (algebraMap K₀ L' c))) = algebraMap K₀ L' (D c)
      rw [hc1, hD_adj, hD_L]
      apply Subtype.ext
      change algebraMap K₀ Kbar (D c) = algebraMap K₀ Kbar (D c)
      rfl

end DerivationExtension

/-! ## Section 2: Uniqueness, Commutativity, and Constant Field -/

section ConstantField

/-- Chain rule for a derivation `D : Derivation E L L` extending `D₀ : Derivation E K₀ K₀`
applied to `Polynomial.aeval x p` (`p : K₀[X]`). -/
private theorem derivation_aeval_eq {E K₀ L : Type*} [CommRing E] [CommRing K₀] [CommRing L]
    [Algebra E K₀] [Algebra E L] [Algebra K₀ L] [IsScalarTower E K₀ L]
    (D₀ : Derivation E K₀ K₀) (D : Derivation E L L)
    (hExt : ∀ c : K₀, D (algebraMap K₀ L c) = algebraMap K₀ L (D₀ c))
    (x : L) (p : K₀[X]) :
    D (Polynomial.aeval x p) =
      Polynomial.aeval x (p.sum fun n c ↦ Polynomial.monomial n (D₀ c)) +
        Polynomial.aeval x p.derivative * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul,
      Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add]), map_add]
    ring
  | monomial n c =>
    rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.aeval_monomial,
      Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    rw [D.leibniz, hExt c, D.leibniz_pow]
    simp only [smul_eq_mul, map_mul, map_natCast]
    ring

/-- Any `E`-derivation on an algebraic extension `L / K₀` (char 0) that vanishes on `K₀`
is identically zero. -/
private theorem derivation_eq_zero_of_eq_zero_on_base {E K₀ L : Type*}
    [Field E] [CharZero E] [Field K₀] [Field L]
    [Algebra E K₀] [Algebra E L] [Algebra K₀ L] [IsScalarTower E K₀ L]
    [Algebra.IsIntegral K₀ L]
    (Δ : Derivation E L L) (h0 : ∀ c : K₀, Δ (algebraMap K₀ L c) = 0) (x : L) :
    Δ x = 0 := by
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap E K₀).injective
  let q := minpoly K₀ x
  have halg : IsIntegral K₀ x := Algebra.IsIntegral.isIntegral x
  have hq_sep : q.Separable := (minpoly.irreducible halg).separable
  have hq_x : Polynomial.aeval x q = 0 := minpoly.aeval K₀ x
  have hq_deriv_ne : Polynomial.aeval x q.derivative ≠ 0 :=
    hq_sep.aeval_derivative_ne_zero hq_x
  have hchain := derivation_aeval_eq (0 : Derivation E K₀ K₀) Δ
    (fun c ↦ by simp [h0 c]) x q
  rw [hq_x, map_zero] at hchain
  have hsum : (q.sum fun n c ↦ Polynomial.monomial n ((0 : Derivation E K₀ K₀) c)) = 0 := by
    simp [Polynomial.sum_def]
  rw [hsum, map_zero, zero_add] at hchain
  exact (mul_eq_zero.mp hchain.symm).resolve_left hq_deriv_ne

/-- Lie bracket `[D₁, D₂] = D₁ ∘ D₂ - D₂ ∘ D₁` of two `E`-derivations is an `E`-derivation. -/
private noncomputable def derivLieBracket {E L : Type*} [CommRing E] [CommRing L] [Algebra E L]
    (D₁ D₂ : Derivation E L L) : Derivation E L L where
  toFun x := D₁ (D₂ x) - D₂ (D₁ x)
  map_add' x y := by simp only [map_add]; ring
  map_smul' r x := by
    change D₁ (D₂ (r • x)) - D₂ (D₁ (r • x)) = r • (D₁ (D₂ x) - D₂ (D₁ x))
    rw [D₂.map_smul, D₁.map_smul, D₁.map_smul, D₂.map_smul, smul_sub]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change D₁ (D₂ (x * y)) - D₂ (D₁ (x * y)) =
      x • (D₁ (D₂ y) - D₂ (D₁ y)) + y • (D₁ (D₂ x) - D₂ (D₁ x))
    simp only [D₁.leibniz, D₂.leibniz, map_add, smul_eq_mul]
    ring

/-- If two `E`-derivations on an algebraic extension `L / FractionRing R` extend commuting
derivations on `R`, then they commute on all of `L`. -/
private theorem derivation_comm_of_comm_on_ring {E R L : Type*}
    [Field E] [CharZero E] [CommRing R] [IsDomain R] [Field L]
    [Algebra E R] [Algebra E L] [Algebra (FractionRing R) L]
    [IsScalarTower E (FractionRing R) L]
    [Algebra.IsIntegral (FractionRing R) L]
    (d₁ d₂ : Derivation E R R) (hcomm : ∀ a : R, d₁ (d₂ a) = d₂ (d₁ a))
    (D₁ D₂ : Derivation E L L)
    (h₁ : ∀ c : FractionRing R,
      D₁ (algebraMap (FractionRing R) L c) = algebraMap (FractionRing R) L (extendFractionRing d₁ c))
    (h₂ : ∀ c : FractionRing R,
      D₂ (algebraMap (FractionRing R) L c) = algebraMap (FractionRing R) L (extendFractionRing d₂ c))
    (x : L) : D₁ (D₂ x) = D₂ (D₁ x) := by
  let Δ := derivLieBracket D₁ D₂
  have hΔ_ring : ∀ a : R, Δ (algebraMap (FractionRing R) L (algebraMap R (FractionRing R) a)) = 0 := by
    intro a
    change D₁ (D₂ (algebraMap (FractionRing R) L (algebraMap R (FractionRing R) a))) -
      D₂ (D₁ (algebraMap (FractionRing R) L (algebraMap R (FractionRing R) a))) = 0
    rw [h₂, extendFractionRing_algebraMap, h₁, extendFractionRing_algebraMap,
      h₁, extendFractionRing_algebraMap, h₂, extendFractionRing_algebraMap, hcomm a, sub_self]
  have hΔ_base : ∀ c : FractionRing R, Δ (algebraMap (FractionRing R) L c) = 0 := by
    intro c
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) c
    have hmul : IsLocalization.mk' (FractionRing R) a b * algebraMap R (FractionRing R) b =
        algebraMap R (FractionRing R) a := IsLocalization.mk'_spec _ a b
    have h1 : Δ (algebraMap (FractionRing R) L (IsLocalization.mk' (FractionRing R) a b) *
        algebraMap (FractionRing R) L (algebraMap R (FractionRing R) b)) = 0 := by
      rw [← map_mul, hmul, hΔ_ring a]
    rw [Δ.leibniz, hΔ_ring b, smul_zero, zero_add, smul_eq_mul] at h1
    have hb_ne : algebraMap (FractionRing R) L (algebraMap R (FractionRing R) b) ≠ 0 := by
      have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
      have h1' : algebraMap R (FractionRing R) b ≠ 0 :=
        (IsFractionRing.injective R (FractionRing R)).ne_iff' (map_zero _) |>.mpr hb0
      exact (algebraMap (FractionRing R) L).injective.ne_iff' (map_zero _) |>.mpr h1'
    exact (mul_eq_zero.mp h1).resolve_left hb_ne
  exact sub_eq_zero.mp (derivation_eq_zero_of_eq_zero_on_base Δ hΔ_base x)

/-- Over a characteristic-zero field `E`, a polynomial `p ∈ E[t_0, ..., t_{n'-1}]` with all
partial derivatives zero is constant (`p = C (constantCoeff p)`). -/
private theorem mvPoly_eq_C_of_pderiv_eq_zero {E : Type*} [Field E] [CharZero E] {n : ℕ}
    (p : MvPolynomial (Fin n) E) (hp : ∀ k : Fin n, MvPolynomial.pderiv k p = 0) :
    p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  ext m
  by_cases hm : m = 0
  · subst hm
    simp [MvPolynomial.constantCoeff_eq]
  · rw [MvPolynomial.coeff_C, ite_eq_right (fun h ↦ absurd h.symm hm)]
    obtain ⟨k, hk⟩ : ∃ k : Fin n, m k ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (Finsupp.ext h)
    have h1 : (MvPolynomial.pderiv k p).coeff (m - Finsupp.single k 1) = 0 := by
      simp [hp k]
    rw [MvPolynomial.coeff_pderiv] at h1
    have hadd : m - Finsupp.single k 1 + Finsupp.single k 1 = m := by
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [hjk]
    rw [hadd] at h1
    have hcast : ((↑((m - Finsupp.single k 1 : Fin n →₀ ℕ) k) : E) + 1) ≠ 0 := by
      norm_cast
    exact (mul_eq_zero.mp h1).resolve_right hcast

/-- If `b ∣ pderiv k b` in `E[t_0, ..., t_{n'-1}]` (`b ≠ 0`), then `pderiv k b = 0`. -/
private theorem pderiv_eq_zero_of_dvd {E : Type*} [Field E] {n : ℕ} (k : Fin n)
    (b : MvPolynomial (Fin n) E) (hb : b ≠ 0) (hdvd : b ∣ MvPolynomial.pderiv k b) :
    MvPolynomial.pderiv k b = 0 := by
  by_contra hne
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq; exact hne hq
  have hdeg_le : b.degreeOf k ≤ (b * q).degreeOf k := by
    have h1 := MvPolynomial.degreeOf_mul_eq (n := k) (p := b) (q := q) hb hq_ne
    omega
  rw [← hq] at hdeg_le
  have hdeg_lt : (MvPolynomial.pderiv k b).degreeOf k < b.degreeOf k := by
    rw [MvPolynomial.degreeOf_eq_sup]
    have hsup_pos : 0 < b.degreeOf k := by
      by_contra h0
      push Not at h0
      have hb0 : b.degreeOf k = 0 := Nat.le_zero.mp h0
      apply hne
      ext m
      rw [MvPolynomial.coeff_pderiv]
      change b.coeff (m + Finsupp.single k 1) * (↑(m k) + 1) = 0
      have hcoeff0 : b.coeff (m + Finsupp.single k 1) = 0 := by
        by_contra hc
        have hmem : m + Finsupp.single k 1 ∈ b.support := MvPolynomial.mem_support_iff.mpr hc
        have hle : (m + Finsupp.single k 1 : Fin n →₀ ℕ) k ≤ b.degreeOf k :=
          MvPolynomial.le_degreeOf_of_mem_support k hmem
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hb0] at hle
        omega
      rw [hcoeff0, zero_mul]
    rw [Finset.sup_lt_iff hsup_pos]
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hc : b.coeff (m + Finsupp.single k 1) ≠ 0 := left_ne_zero_of_mul hm
    have hle : (m + Finsupp.single k 1 : Fin n →₀ ℕ) k ≤ b.degreeOf k :=
      MvPolynomial.le_degreeOf_of_mem_support k (MvPolynomial.mem_support_iff.mpr hc)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  omega

/-- Constant field of `E(t_0, ..., t_{n'-1})` under `∂/∂t_0, ..., ∂/∂t_{n'-1}` is `E`. -/
private theorem frac_const_of_deriv_eq_zero {E : Type*} [Field E] [CharZero E] {n : ℕ}
    (c : FractionRing (MvPolynomial (Fin n) E))
    (hc : ∀ k : Fin n, extendFractionRing (MvPolynomial.pderiv (R := E) k) c = 0) :
    ∃ e : E, c = algebraMap E (FractionRing (MvPolynomial (Fin n) E)) e := by
  obtain ⟨a, b, hrel, rfl⟩ :=
    IsFractionRing.exists_reduced_fraction (MvPolynomial (Fin n) E) c
  have hb_ne : (b : MvPolynomial (Fin n) E) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hba : ∀ k : Fin n,
      (b : MvPolynomial (Fin n) E) * MvPolynomial.pderiv k a =
        a * MvPolynomial.pderiv k (b : MvPolynomial (Fin n) E) := by
    intro k
    let D₀ := extendFractionRing (MvPolynomial.pderiv (R := E) k)
    have hspec : IsLocalization.mk' (FractionRing (MvPolynomial (Fin n) E)) a b *
        algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) b =
        algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) a :=
      IsLocalization.mk'_spec (FractionRing (MvPolynomial (Fin n) E)) a b
    have hD : D₀ (IsLocalization.mk' (FractionRing (MvPolynomial (Fin n) E)) a b *
        algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) b) =
        D₀ (algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) a) :=
      congrArg D₀ hspec
    rw [D₀.leibniz, hc k, smul_zero, add_zero, smul_eq_mul,
      extendFractionRing_algebraMap, extendFractionRing_algebraMap] at hD
    have hmul := congrArg (· * algebraMap (MvPolynomial (Fin n) E)
      (FractionRing (MvPolynomial (Fin n) E)) b) hD
    have hlhs : IsLocalization.mk' (FractionRing (MvPolynomial (Fin n) E)) a b *
        algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
          (MvPolynomial.pderiv k (b : MvPolynomial (Fin n) E)) *
        algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) b =
        algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
          (a * MvPolynomial.pderiv k (b : MvPolynomial (Fin n) E)) := by
      calc IsLocalization.mk' (FractionRing (MvPolynomial (Fin n) E)) a b *
            algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
              (MvPolynomial.pderiv k (b : MvPolynomial (Fin n) E)) *
            algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) b
          = (IsLocalization.mk' (FractionRing (MvPolynomial (Fin n) E)) a b *
              algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) b) *
            algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
              (MvPolynomial.pderiv k (b : MvPolynomial (Fin n) E)) := by ring
        _ = algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) a *
            algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
              (MvPolynomial.pderiv k (b : MvPolynomial (Fin n) E)) := by rw [hspec]
        _ = algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
              (a * MvPolynomial.pderiv k (b : MvPolynomial (Fin n) E)) := by rw [map_mul]
    rw [hlhs, ← map_mul, mul_comm (MvPolynomial.pderiv k a)] at hmul
    exact (IsFractionRing.injective (MvPolynomial (Fin n) E)
      (FractionRing (MvPolynomial (Fin n) E)) hmul).symm
  have hb_pderiv : ∀ k : Fin n, MvPolynomial.pderiv k (b : MvPolynomial (Fin n) E) = 0 := by
    intro k
    have hdvd : (b : MvPolynomial (Fin n) E) ∣
        a * MvPolynomial.pderiv k (b : MvPolynomial (Fin n) E) :=
      ⟨MvPolynomial.pderiv k a, (hba k).symm⟩
    have hdvd' : (b : MvPolynomial (Fin n) E) ∣
        MvPolynomial.pderiv k (b : MvPolynomial (Fin n) E) :=
      UniqueFactorizationMonoid.dvd_of_dvd_mul_left_of_no_prime_factors hb_ne
        (fun p hpb hpa hp ↦ hp.not_isUnit (hrel hpa hpb)) (by rw [mul_comm]; exact hdvd)
    exact pderiv_eq_zero_of_dvd k (b : MvPolynomial (Fin n) E) hb_ne hdvd'
  have hb_C : (b : MvPolynomial (Fin n) E) =
      MvPolynomial.C (MvPolynomial.constantCoeff (b : MvPolynomial (Fin n) E)) :=
    mvPoly_eq_C_of_pderiv_eq_zero (b : MvPolynomial (Fin n) E) hb_pderiv
  have ha_pderiv : ∀ k : Fin n, MvPolynomial.pderiv k a = 0 := by
    intro k
    have h1 := hba k
    rw [hb_pderiv k, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hb_ne
  have ha_C : a = MvPolynomial.C (MvPolynomial.constantCoeff a) :=
    mvPoly_eq_C_of_pderiv_eq_zero a ha_pderiv
  have hb0_ne : MvPolynomial.constantCoeff (b : MvPolynomial (Fin n) E) ≠ 0 := by
    intro h0; apply hb_ne; rw [hb_C, h0, map_zero]
  refine ⟨MvPolynomial.constantCoeff a /
    MvPolynomial.constantCoeff (b : MvPolynomial (Fin n) E), ?_⟩
  have hspec : IsLocalization.mk' (FractionRing (MvPolynomial (Fin n) E)) a b *
      algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) b =
      algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) a :=
    IsLocalization.mk'_spec (FractionRing (MvPolynomial (Fin n) E)) a b
  have hbK_ne : algebraMap (MvPolynomial (Fin n) E)
      (FractionRing (MvPolynomial (Fin n) E)) b ≠ 0 :=
    (IsFractionRing.injective (MvPolynomial (Fin n) E)
      (FractionRing (MvPolynomial (Fin n) E))).ne_iff' (map_zero _) |>.mpr hb_ne
  apply mul_right_cancel₀ hbK_ne
  rw [hspec]
  have ha_eq : algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) a =
      algebraMap E (FractionRing (MvPolynomial (Fin n) E)) (MvPolynomial.constantCoeff a) := by
    rw [ha_C, MvPolynomial.constantCoeff_C]; rfl
  have hb_eq : algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E)) b =
      algebraMap E (FractionRing (MvPolynomial (Fin n) E))
        (MvPolynomial.constantCoeff (b : MvPolynomial (Fin n) E)) := by
    rw [hb_C, MvPolynomial.constantCoeff_C]; rfl
  rw [ha_eq, hb_eq, ← map_mul, div_mul_cancel₀ _ hb0_ne]

/-- Constant field of any algebraic extension `L / E(t_0, ..., t_{n'-1})` (over algebraically
closed characteristic-zero `E`) under derivations extending `∂/∂t_k` is `E`. -/
private theorem const_field_eq_base {E : Type*} [Field E] [CharZero E] [IsAlgClosed E] {n : ℕ}
    {L : Type*} [Field L] [Algebra E L]
    [Algebra (FractionRing (MvPolynomial (Fin n) E)) L]
    [IsScalarTower E (FractionRing (MvPolynomial (Fin n) E)) L]
    [Algebra.IsIntegral (FractionRing (MvPolynomial (Fin n) E)) L]
    (D : Fin n → Derivation E L L)
    (hExt : ∀ k c, D k (algebraMap (FractionRing (MvPolynomial (Fin n) E)) L c) =
      algebraMap (FractionRing (MvPolynomial (Fin n) E)) L
        (extendFractionRing (MvPolynomial.pderiv (R := E) k) c))
    (x : L) (hx : ∀ k : Fin n, D k x = 0) :
    ∃ e : E, x = algebraMap E L e := by
  let R := MvPolynomial (Fin n) E
  let K₀ := FractionRing R
  let q : K₀[X] := minpoly K₀ x
  have halg : IsIntegral K₀ x := Algebra.IsIntegral.isIntegral x
  have hq_monic : q.Monic := minpoly.monic halg
  have hq_x : Polynomial.aeval x q = 0 := minpoly.aeval K₀ x
  -- Every coefficient of q has D₀ k (q.coeff i) = 0
  have hcoeff_zero : ∀ (k : Fin n) (i : ℕ),
      extendFractionRing (MvPolynomial.pderiv (R := E) k) (q.coeff i) = 0 := by
    intro k
    let D₀ := extendFractionRing (MvPolynomial.pderiv (R := E) k)
    let q_k : K₀[X] := q.sum fun m c ↦ Polynomial.monomial m (D₀ c)
    have hqk_x : Polynomial.aeval x q_k = 0 := by
      have hchain := derivation_aeval_eq D₀ (D k) (hExt k) x q
      rw [hq_x, map_zero, hx k, mul_zero, add_zero] at hchain
      exact hchain.symm
    have hqk_coeff : ∀ i : ℕ, q_k.coeff i = D₀ (q.coeff i) := by
      intro i
      rw [← Polynomial.lcoeff_apply, show q_k = ∑ m ∈ q.support, Polynomial.monomial m (D₀ (q.coeff m))
        from Polynomial.sum_def _ _, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq']
      split_ifs with hi
      · rfl
      · rw [Polynomial.notMem_support_iff.mp hi, map_zero]
    have hqk_eq_zero : q_k = 0 := by
      by_contra hne
      have hdeg_lt : q_k.natDegree < q.natDegree := by
        have hle : q_k.natDegree ≤ q.natDegree := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          rw [hqk_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]
        have hne_top : q_k.coeff q.natDegree = 0 := by
          rw [hqk_coeff, Polynomial.coeff_natDegree, hq_monic.leadingCoeff, D₀.map_one_eq_zero]
        have hne_deg : q_k.natDegree ≠ q.natDegree := fun heq ↦
          Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq, hne_top])
        omega
      have hle_deg := minpoly.degree_le_of_ne_zero K₀ x hne hqk_x
      have hlt_deg : q_k.degree < q.degree := Polynomial.degree_lt_degree hdeg_lt
      exact not_lt.mpr hle_deg hlt_deg
    intro i
    rw [← hqk_coeff i, hqk_eq_zero, Polynomial.coeff_zero]
  -- Hence every coefficient of q lies in E
  have hcoeff_E : ∀ i : ℕ, ∃ e : E, q.coeff i = algebraMap E K₀ e := fun i ↦
    frac_const_of_deriv_eq_zero (q.coeff i) (fun k ↦ hcoeff_zero k i)
  choose coeffE hcoeffE using hcoeff_E
  let q_E : E[X] := ∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.monomial i (coeffE i)
  have hq_map : q_E.map (algebraMap E K₀) = q := by
    ext i
    rw [Polynomial.coeff_map, ← Polynomial.lcoeff_apply, show q_E =
      ∑ j ∈ Finset.range (q.natDegree + 1), Polynomial.monomial j (coeffE j) from rfl, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hi
    · exact (hcoeffE i).symm
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hqE_ne : q_E ≠ 0 := by
    intro h0
    have : q = 0 := by rw [← hq_map, h0, Polynomial.map_zero]
    exact hq_monic.ne_zero this
  have hqE_x : Polynomial.aeval x q_E = 0 := by
    have h1 : Polynomial.aeval x (q_E.map (algebraMap E K₀)) = Polynomial.aeval x q_E := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [← h1, hq_map, hq_x]
  -- Since E is algebraically closed, q_E splits over E, so x is the image of some root of q_E
  have hsplits : q_E.Splits := IsAlgClosed.splits q_E
  rw [Polynomial.splits_iff_exists_multiset] at hsplits
  rcases hsplits with ⟨roots, hroots⟩
  have hprod : (roots.map (fun r ↦ x - algebraMap E L r)).prod = 0 := by
    have h1 := congrArg (Polynomial.aeval x) hroots
    rw [hqE_x, map_mul, Polynomial.aeval_C, map_multiset_prod] at h1
    simp only [Multiset.map_map, Function.comp_def, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C] at h1
    have hlead : algebraMap E L q_E.leadingCoeff ≠ 0 :=
      (algebraMap E L).injective.ne_iff' (map_zero _) |>.mpr
        (Polynomial.leadingCoeff_ne_zero.mpr hqE_ne)
    exact (mul_eq_zero.mp h1.symm).resolve_left hlead
  obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
  exact ⟨r, sub_eq_zero.mp hr⟩

end ConstantField

/-! ## Section 3: Linear Substitution, Primality, and Homogeneous Cubic Factorization -/

section LinearFactorization

/-- Normalized linear form `X i₀ + ∑_{m ≠ i₀} C (α m) * X m`. -/
private noncomputable def linearForm {K : Type*} [CommRing K] {n : ℕ}
    (i₀ : Fin n) (α : Fin n → K) : MvPolynomial (Fin n) K :=
  MvPolynomial.X i₀ + ∑ m ∈ Finset.univ.erase i₀, MvPolynomial.C (α m) * MvPolynomial.X m

/-- Substitution `X i₀ ↦ - ∑_{m ≠ i₀} C (α m) * X m`, fixing `X m` for `m ≠ i₀`. -/
private noncomputable def linearSubst {K : Type*} [CommRing K] {n : ℕ}
    (i₀ : Fin n) (α : Fin n → K) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun j ↦
    if j = i₀ then - ∑ m ∈ Finset.univ.erase i₀, MvPolynomial.C (α m) * MvPolynomial.X m
    else MvPolynomial.X j

private theorem linearForm_isHomogeneous {K : Type*} [CommRing K] {n : ℕ}
    (i₀ : Fin n) (α : Fin n → K) : (linearForm i₀ α).IsHomogeneous 1 := by
  unfold linearForm
  refine (MvPolynomial.isHomogeneous_X K i₀).add ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ ↦ ?_
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) (α m)).mul (MvPolynomial.isHomogeneous_X K m)

private theorem weight_one_eq_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    Finsupp.weight 1 m = m.sum (fun _ k ↦ k) := by
  simp [Finsupp.weight_apply]

private theorem linearForm_ne_zero {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (i₀ : Fin n) (α : Fin n → K) : linearForm i₀ α ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff (Finsupp.single i₀ 1)) h0
  rw [linearForm, MvPolynomial.coeff_add, MvPolynomial.coeff_X, MvPolynomial.coeff_sum] at hc
  have hsum : ∑ x ∈ Finset.univ.erase i₀,
      (MvPolynomial.C (α x) * MvPolynomial.X x).coeff (Finsupp.single i₀ 1) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hne : m ≠ i₀ := Finset.ne_of_mem_erase hm
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have hsing : Finsupp.single m 1 ≠ Finsupp.single i₀ 1 := fun h ↦
      hne (by have := congrArg (fun f : Fin n →₀ ℕ ↦ f m) h; simp [hne] at this)
    rw [ite_eq_right (fun h ↦ absurd h hsing), mul_zero]
  rw [hsum, add_zero] at hc
  simp at hc

private theorem linearSubst_isHomogeneous {K : Type*} [CommRing K] {n d : ℕ}
    (i₀ : Fin n) (α : Fin n → K) {P : MvPolynomial (Fin n) K} (hP : P.IsHomogeneous d) :
    (linearSubst i₀ α P).IsHomogeneous d := by
  have hgen : ∀ j : Fin n, (linearSubst i₀ α (MvPolynomial.X j)).IsHomogeneous 1 := by
    intro j
    simp only [linearSubst, MvPolynomial.aeval_X]
    split_ifs with hj
    · refine MvPolynomial.IsHomogeneous.neg ?_
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ ↦ ?_
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (α m)).mul
        (MvPolynomial.isHomogeneous_X K m)
    · exact MvPolynomial.isHomogeneous_X K j
  have heq : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := P.as_sum
  rw [heq, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hdeg : m.sum (fun _ k ↦ k) = d := by
    rw [← weight_one_eq_sum]; exact hP (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    map_finsuppProd]
  have hprod : (m.prod fun j k ↦ (linearSubst i₀ α (MvPolynomial.X j)) ^ k).IsHomogeneous d := by
    rw [← hdeg, Finsupp.prod, Finsupp.sum]
    clear hdeg hm heq hP
    induction m.support using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one (Fin n) K
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_pow : ((linearSubst i₀ α (MvPolynomial.X a)) ^ (m a)).IsHomogeneous (m a) := by
        simpa using (hgen a).pow (m a)
      exact ha_pow.mul ih
  rw [MvPolynomial.algebraMap_eq]
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) (P.coeff m)).mul hprod

private theorem linearSubst_idemp {K : Type*} [CommRing K] {n : ℕ}
    (i₀ : Fin n) (α : Fin n → K) (Q : MvPolynomial (Fin n) K) :
    linearSubst i₀ α (linearSubst i₀ α Q) = linearSubst i₀ α Q := by
  have hcomp : (linearSubst i₀ α).comp (linearSubst i₀ α) = linearSubst i₀ α := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, linearSubst, MvPolynomial.aeval_X]
    split_ifs with hj
    · rw [map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m ≠ i₀ := Finset.ne_of_mem_erase hm
      simp [hne]
    · simp [hj]
  exact AlgHom.congr_fun hcomp Q

/-- `linearForm i₀ α ∣ Q ↔ linearSubst i₀ α Q = 0`. -/
private theorem linearForm_dvd_iff {K : Type*} [CommRing K] {n : ℕ}
    (i₀ : Fin n) (α : Fin n → K) (Q : MvPolynomial (Fin n) K) :
    linearForm i₀ α ∣ Q ↔ linearSubst i₀ α Q = 0 := by
  let ι : Option {j : Fin n // j ≠ i₀} ≃ Fin n :=
    { toFun := fun o ↦ match o with | none => i₀ | some j => j.1
      invFun := fun j ↦ if h : j = i₀ then none else some ⟨j, h⟩
      left_inv := fun o ↦ by cases o with | none => simp | some j => simp [j.2]
      right_inv := fun j ↦ by by_cases h : j = i₀ <;> simp [h] }
  let e : MvPolynomial (Fin n) K ≃ₐ[K] Polynomial (MvPolynomial {j : Fin n // j ≠ i₀} K) :=
    (MvPolynomial.renameEquiv K ι.symm).trans (MvPolynomial.optionEquivLeft K {j : Fin n // j ≠ i₀})
  let A : MvPolynomial {j : Fin n // j ≠ i₀} K :=
    - ∑ m : {j : Fin n // j ≠ i₀}, MvPolynomial.C (α m.1) * MvPolynomial.X m
  have he_X_i₀ : e (MvPolynomial.X i₀) = Polynomial.X := by
    simp [e, ι]
  have he_X_ne : ∀ j : {j : Fin n // j ≠ i₀},
      e (MvPolynomial.X j.1) = Polynomial.C (MvPolynomial.X j) := by
    intro j
    simp [e, ι, j.2]
  have hsum_eq : ∑ m ∈ Finset.univ.erase i₀, MvPolynomial.C (α m) * MvPolynomial.X m =
      ∑ m : {j : Fin n // j ≠ i₀}, MvPolynomial.C (α m.1) * MvPolynomial.X m.1 := by
    refine Finset.sum_subtype (Finset.univ.erase i₀) (fun j ↦ ?_)
      (fun m ↦ MvPolynomial.C (α m) * MvPolynomial.X m)
    simp
  have he_L : e (linearForm i₀ α) = Polynomial.X - Polynomial.C A := by
    rw [linearForm, hsum_eq, map_add, he_X_i₀, map_sum]
    simp only [map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, he_X_ne]
    simp only [A, map_neg, map_sum, map_mul, sub_neg_eq_add]
    exact congrArg (Polynomial.X + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)
  have heval_eq : ∀ P : MvPolynomial (Fin n) K,
      MvPolynomial.rename Subtype.val (Polynomial.eval A (e P)) = linearSubst i₀ α P := by
    let φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      (MvPolynomial.aeval (R := K) (fun m : {j : Fin n // j ≠ i₀} ↦ MvPolynomial.X m.1)).comp
        ((Polynomial.aeval A).restrictScalars K |>.comp e.toAlgHom)
    have hφ_eq : φ = linearSubst i₀ α := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i₀
      · subst hj
        simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          he_X_i₀, AlgHom.coe_restrictScalars', Polynomial.aeval_X, A, map_neg, map_sum,
          map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.aeval_X,
          linearSubst, ite_true]
        simp only [MvPolynomial.algebraMap_eq]
        rw [hsum_eq]
      · simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          he_X_ne ⟨j, hj⟩, AlgHom.coe_restrictScalars', Polynomial.aeval_C, MvPolynomial.aeval_X,
          linearSubst, ite_eq_right (fun h ↦ absurd h hj)]
        simp
    intro P
    have h1 := AlgHom.congr_fun hφ_eq P
    rw [← h1]
    simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgHom.coe_restrictScalars', Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [Algebra.algebraMap_self, Polynomial.map_id, MvPolynomial.rename_eq_aeval]
    rfl
  have hren_inj : Function.Injective (MvPolynomial.rename (R := K) (Subtype.val : {j : Fin n // j ≠ i₀} → Fin n)) :=
    MvPolynomial.rename_injective _ Subtype.val_injective
  calc linearForm i₀ α ∣ Q
      ↔ e (linearForm i₀ α) ∣ e Q := (map_dvd_iff e.toMulEquiv).symm
    _ ↔ Polynomial.X - Polynomial.C A ∣ e Q := by rw [he_L]
    _ ↔ (e Q).IsRoot A := Polynomial.dvd_iff_isRoot
    _ ↔ Polynomial.eval A (e Q) = 0 := Iff.rfl
    _ ↔ MvPolynomial.rename Subtype.val (Polynomial.eval A (e Q)) = 0 := by
      constructor
      · intro h; rw [h, map_zero]
      · intro h; exact hren_inj (by rw [h, map_zero])
    _ ↔ linearSubst i₀ α Q = 0 := by rw [heval_eq Q]

private theorem linearForm_dvd_mul {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (i₀ : Fin n) (α : Fin n → K) (Q₁ Q₂ : MvPolynomial (Fin n) K) :
    linearForm i₀ α ∣ Q₁ * Q₂ ↔ linearForm i₀ α ∣ Q₁ ∨ linearForm i₀ α ∣ Q₂ := by
  simp only [linearForm_dvd_iff, map_mul, mul_eq_zero]

private theorem linearForm_dvd_sub_linearSubst {K : Type*} [CommRing K] {n : ℕ}
    (i₀ : Fin n) (α : Fin n → K) (Q : MvPolynomial (Fin n) K) :
    linearForm i₀ α ∣ Q - linearSubst i₀ α Q := by
  rw [linearForm_dvd_iff, map_sub, linearSubst_idemp, sub_self]

/-- Over a domain, any factors of a nonzero homogeneous polynomial are homogeneous and their
total degrees sum to the degree of the product. -/
private theorem isHomogeneous_of_mul_isHomogeneous {K : Type*} [CommRing K] [IsDomain K]
    {n d : ℕ} {A B : MvPolynomial (Fin n) K}
    (hAB_ne : A * B ≠ 0) (hAB_hom : (A * B).IsHomogeneous d) :
    A.IsHomogeneous A.totalDegree ∧ B.IsHomogeneous B.totalDegree ∧
      A.totalDegree + B.totalDegree = d := by
  have hA_ne : A ≠ 0 := left_ne_zero_of_mul hAB_ne
  have hB_ne : B ≠ 0 := right_ne_zero_of_mul hAB_ne
  have hA_supp : A.support.Nonempty := MvPolynomial.support_nonempty.mpr hA_ne
  have hB_supp : B.support.Nonempty := MvPolynomial.support_nonempty.mpr hB_ne
  let degM : (Fin n →₀ ℕ) → ℕ := Finsupp.degree
  let a_min : ℕ := A.support.inf' hA_supp degM
  let b_min : ℕ := B.support.inf' hB_supp degM
  have ha_min_le : ∀ m ∈ A.support, a_min ≤ degM m := fun m hm ↦ Finset.inf'_le degM hm
  have hb_min_le : ∀ m ∈ B.support, b_min ≤ degM m := fun m hm ↦ Finset.inf'_le degM hm
  have ha_le_max : ∀ m ∈ A.support, degM m ≤ A.totalDegree := fun m hm ↦
    Finset.le_sup (f := degM) hm
  have hb_le_max : ∀ m ∈ B.support, degM m ≤ B.totalDegree := fun m hm ↦
    Finset.le_sup (f := degM) hm
  have hhom_ne_of_mem : ∀ (P : MvPolynomial (Fin n) K) (k : ℕ),
      (∃ m ∈ P.support, degM m = k) → MvPolynomial.homogeneousComponent k P ≠ 0 := by
    intro P k ⟨m, hm, hmk⟩ h0
    have hc := congrArg (fun q : MvPolynomial (Fin n) K ↦ q.coeff m) h0
    rw [MvPolynomial.coeff_homogeneousComponent] at hc
    simp only [show Finsupp.degree m = k from hmk, ite_true] at hc
    exact MvPolynomial.mem_support_iff.mp hm (by simpa using hc)
  have hAmin_ne : MvPolynomial.homogeneousComponent a_min A ≠ 0 := by
    obtain ⟨m, hm, hmk⟩ := Finset.exists_mem_eq_inf' hA_supp degM
    exact hhom_ne_of_mem A a_min ⟨m, hm, hmk.symm⟩
  have hBmin_ne : MvPolynomial.homogeneousComponent b_min B ≠ 0 := by
    obtain ⟨m, hm, hmk⟩ := Finset.exists_mem_eq_inf' hB_supp degM
    exact hhom_ne_of_mem B b_min ⟨m, hm, hmk.symm⟩
  have hAmax_ne : MvPolynomial.homogeneousComponent A.totalDegree A ≠ 0 := by
    obtain ⟨m, hm, hmk⟩ := Finset.exists_mem_eq_sup' hA_supp degM
    have heq : A.totalDegree = A.support.sup' hA_supp degM := by
      rw [MvPolynomial.totalDegree, Finset.sup'_eq_sup]; rfl
    exact hhom_ne_of_mem A A.totalDegree ⟨m, hm, by rw [heq, hmk]⟩
  have hBmax_ne : MvPolynomial.homogeneousComponent B.totalDegree B ≠ 0 := by
    obtain ⟨m, hm, hmk⟩ := Finset.exists_mem_eq_sup' hB_supp degM
    have heq : B.totalDegree = B.support.sup' hB_supp degM := by
      rw [MvPolynomial.totalDegree, Finset.sup'_eq_sup]; rfl
    exact hhom_ne_of_mem B B.totalDegree ⟨m, hm, by rw [heq, hmk]⟩
  have hdegM_add : ∀ p q : Fin n →₀ ℕ, degM (p + q) = degM p + degM q := fun p q ↦
    map_add Finsupp.degree p q
  have hmin_eq : a_min + b_min = d := by
    have h1 : MvPolynomial.homogeneousComponent (a_min + b_min) (A * B) =
        MvPolynomial.homogeneousComponent a_min A * MvPolynomial.homogeneousComponent b_min B := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      split_ifs with hm
      · refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq ↦ ?_
        rw [Finset.mem_antidiagonal] at hpq
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
        by_cases hA0 : A.coeff p = 0
        · simp [hA0]
        · by_cases hB0 : B.coeff q = 0
          · simp [hB0]
          · have hp_ge : a_min ≤ degM p := ha_min_le p (MvPolynomial.mem_support_iff.mpr hA0)
            have hq_ge : b_min ≤ degM q := hb_min_le q (MvPolynomial.mem_support_iff.mpr hB0)
            have hsum_pq : degM p + degM q = a_min + b_min := by rw [← hdegM_add, hpq]; exact hm
            simp only [show Finsupp.degree p = a_min by change degM p = a_min; omega,
              show Finsupp.degree q = b_min by change degM q = b_min; omega, ite_true]
      · symm
        refine Finset.sum_eq_zero fun ⟨p, q⟩ hpq ↦ ?_
        rw [Finset.mem_antidiagonal] at hpq
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hp hq
        · exfalso; apply hm
          change degM m = a_min + b_min
          rw [← hpq, hdegM_add]
          dsimp only [degM] at hp hq ⊢
          omega
        · simp
        · simp
        · simp
    have hne0 : MvPolynomial.homogeneousComponent (a_min + b_min) (A * B) ≠ 0 := by
      rw [h1]; exact mul_ne_zero hAmin_ne hBmin_ne
    rw [MvPolynomial.homogeneousComponent_of_mem hAB_hom] at hne0
    by_contra hne_d
    exact hne0 (ite_eq_right (fun h ↦ absurd h hne_d))
  have hmax_eq : A.totalDegree + B.totalDegree = d := by
    have h1 : MvPolynomial.homogeneousComponent (A.totalDegree + B.totalDegree) (A * B) =
        MvPolynomial.homogeneousComponent A.totalDegree A *
          MvPolynomial.homogeneousComponent B.totalDegree B := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      split_ifs with hm
      · refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq ↦ ?_
        rw [Finset.mem_antidiagonal] at hpq
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
        by_cases hA0 : A.coeff p = 0
        · simp [hA0]
        · by_cases hB0 : B.coeff q = 0
          · simp [hB0]
          · have hp_le : degM p ≤ A.totalDegree := ha_le_max p (MvPolynomial.mem_support_iff.mpr hA0)
            have hq_le : degM q ≤ B.totalDegree := hb_le_max q (MvPolynomial.mem_support_iff.mpr hB0)
            have hsum_pq : degM p + degM q = A.totalDegree + B.totalDegree := by
              rw [← hdegM_add, hpq]; exact hm
            simp only [show Finsupp.degree p = A.totalDegree by change degM p = A.totalDegree; omega,
              show Finsupp.degree q = B.totalDegree by change degM q = B.totalDegree; omega, ite_true]
      · symm
        refine Finset.sum_eq_zero fun ⟨p, q⟩ hpq ↦ ?_
        rw [Finset.mem_antidiagonal] at hpq
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hp hq
        · exfalso; apply hm
          change degM m = A.totalDegree + B.totalDegree
          rw [← hpq, hdegM_add]
          dsimp only [degM] at hp hq ⊢
          omega
        · simp
        · simp
        · simp
    have hne0 : MvPolynomial.homogeneousComponent (A.totalDegree + B.totalDegree) (A * B) ≠ 0 := by
      rw [h1]; exact mul_ne_zero hAmax_ne hBmax_ne
    rw [MvPolynomial.homogeneousComponent_of_mem hAB_hom] at hne0
    by_contra hne_d
    exact hne0 (ite_eq_right (fun h ↦ absurd h hne_d))
  have ha_le : a_min ≤ A.totalDegree := by
    obtain ⟨m, hm⟩ := hA_supp
    exact (ha_min_le m hm).trans (ha_le_max m hm)
  have hb_le : b_min ≤ B.totalDegree := by
    obtain ⟨m, hm⟩ := hB_supp
    exact (hb_min_le m hm).trans (hb_le_max m hm)
  refine ⟨?_, ?_, hmax_eq⟩
  · intro m hm
    have h1 := ha_min_le m (MvPolynomial.mem_support_iff.mpr hm)
    have h2 := ha_le_max m (MvPolynomial.mem_support_iff.mpr hm)
    rw [weight_one_eq_sum]; change degM m = A.totalDegree; omega
  · intro m hm
    have h1 := hb_min_le m (MvPolynomial.mem_support_iff.mpr hm)
    have h2 := hb_le_max m (MvPolynomial.mem_support_iff.mpr hm)
    rw [weight_one_eq_sum]; change degM m = B.totalDegree; omega

/-- A nonzero homogeneous polynomial of degree `d ≥ 1` is not a unit. -/
private theorem not_isUnit_of_isHomogeneous_pos {K : Type*} [Field K] {n d : ℕ}
    (hd : 1 ≤ d) {P : MvPolynomial (Fin n) K} (hP_ne : P ≠ 0) (hP_hom : P.IsHomogeneous d) :
    ¬ IsUnit P := by
  rintro ⟨u, rfl⟩
  have h1 : (u : MvPolynomial (Fin n) K) * ((u⁻¹ : (MvPolynomial (Fin n) K)ˣ) : MvPolynomial (Fin n) K) = 1 :=
    u.mul_inv
  have hhom1 : ((u : MvPolynomial (Fin n) K) * ((u⁻¹ : (MvPolynomial (Fin n) K)ˣ) : MvPolynomial (Fin n) K)).IsHomogeneous 0 := by
    rw [h1]; exact MvPolynomial.isHomogeneous_one (Fin n) K
  have hne1 : (u : MvPolynomial (Fin n) K) * ((u⁻¹ : (MvPolynomial (Fin n) K)ˣ) : MvPolynomial (Fin n) K) ≠ 0 := by
    rw [h1]; exact one_ne_zero
  have ⟨_, _, hsum⟩ := isHomogeneous_of_mul_isHomogeneous hne1 hhom1
  have hdeg : (u : MvPolynomial (Fin n) K).totalDegree = d := hP_hom.totalDegree hP_ne
  omega

/-- Any reducible nonzero homogeneous cubic over a field `K` factors as `(linearForm i₀ α) ^ a * R`
with `a ∈ {1, 2, 3}` and `¬ linearForm i₀ α ∣ R`. -/
private theorem exists_linear_factor_of_not_irred_cubic {K : Type*} [Field K] {n : ℕ}
    {P : MvPolynomial (Fin n) K} (hP_ne : P ≠ 0) (hP_hom : P.IsHomogeneous 3)
    (hP_red : ¬ Irreducible P) :
    ∃ (i₀ : Fin n) (α : Fin n → K) (a : ℕ) (R : MvPolynomial (Fin n) K),
      1 ≤ a ∧ a ≤ 3 ∧ P = (linearForm i₀ α) ^ a * R ∧ ¬ linearForm i₀ α ∣ R := by
  have hP_nu : ¬ IsUnit P := not_isUnit_of_isHomogeneous_pos (by omega) hP_ne hP_hom
  have hfac : ∃ A B : MvPolynomial (Fin n) K, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
    by_contra h
    push Not at h
    apply hP_red
    exact ⟨hP_nu, fun A B hAB ↦ by
      by_cases hA : IsUnit A
      · exact Or.inl hA
      · exact Or.inr (h A B hAB hA)⟩
  rcases hfac with ⟨A, B, hAB, hA_nu, hB_nu⟩
  have hAB_ne : A * B ≠ 0 := hAB ▸ hP_ne
  have ⟨hA_hom, hB_hom, hdeg_sum⟩ := isHomogeneous_of_mul_isHomogeneous hAB_ne (hAB ▸ hP_hom)
  have hA_pos : 1 ≤ A.totalDegree := by
    by_contra h0
    have hA0 : A.totalDegree = 0 := by omega
    have hAC : A = MvPolynomial.C (MvPolynomial.constantCoeff A) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hA0
    have hA_ne : A ≠ 0 := left_ne_zero_of_mul hAB_ne
    have hc_ne : MvPolynomial.constantCoeff A ≠ 0 := fun hc ↦ hA_ne (by rw [hAC, hc, map_zero])
    exact hA_nu (by rw [hAC]; exact (IsUnit.mk0 _ hc_ne).map MvPolynomial.C)
  have hB_pos : 1 ≤ B.totalDegree := by
    by_contra h0
    have hB0 : B.totalDegree = 0 := by omega
    have hBC : B = MvPolynomial.C (MvPolynomial.constantCoeff B) := by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hB0
      exact hB0
    have hB_ne : B ≠ 0 := right_ne_zero_of_mul hAB_ne
    have hc_ne : MvPolynomial.constantCoeff B ≠ 0 := fun hc ↦ hB_ne (by rw [hBC, hc, map_zero])
    exact hB_nu (by rw [hBC]; exact (IsUnit.mk0 _ hc_ne).map MvPolynomial.C)
  -- Extract a degree-1 homogeneous factor L₀ of P
  obtain ⟨L₀, hL₀_ne, hL₀_hom, hL₀_dvd⟩ :
      ∃ L₀ : MvPolynomial (Fin n) K, L₀ ≠ 0 ∧ L₀.IsHomogeneous 1 ∧ L₀ ∣ P := by
    by_cases h1 : A.totalDegree = 1
    · exact ⟨A, left_ne_zero_of_mul hAB_ne, h1 ▸ hA_hom, ⟨B, hAB⟩⟩
    · have h2 : B.totalDegree = 1 := by omega
      exact ⟨B, right_ne_zero_of_mul hAB_ne, h2 ▸ hB_hom, ⟨A, by rw [hAB, mul_comm]⟩⟩
  -- Normalize L₀ to linearForm i₀ α
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hL₀_ne
  have hm₀_deg : m₀.sum (fun _ k ↦ k) = 1 := by
    rw [← weight_one_eq_sum]; exact hL₀_hom (MvPolynomial.mem_support_iff.mp hm₀)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, m₀ = Finsupp.single i₀ 1 := by
    have hne0 : m₀ ≠ 0 := fun h ↦ by simp [h] at hm₀_deg
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, m₀ i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hne0 (Finsupp.ext h)
    refine ⟨i₀, Finsupp.ext fun j ↦ ?_⟩
    have hle := Finset.single_le_sum (f := fun i ↦ m₀ i) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hi₀)
    change m₀ i₀ ≤ m₀.sum (fun _ k ↦ k) at hle
    by_cases hj : j = i₀
    · subst hj; simp only [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_apply, ite_eq_right (fun h : i₀ = j ↦ absurd h.symm hj)]
      by_contra hmj
      have hsum2 : m₀ i₀ + m₀ j ≤ m₀.sum (fun _ k ↦ k) := by
        have hsub : ({i₀, j} : Finset (Fin n)) ⊆ m₀.support := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finsupp.mem_support_iff.mpr hi₀
          · exact Finsupp.mem_support_iff.mpr hmj
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ m₀ i) hsub
          (fun _ _ _ ↦ Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hj)] at this
        exact this
      have hmj_pos : 1 ≤ m₀ j := Nat.pos_of_ne_zero hmj
      have hi₀_pos : 1 ≤ m₀ i₀ := Nat.pos_of_ne_zero hi₀
      omega
  subst hi₀
  set c₀ : K := L₀.coeff (Finsupp.single i₀ 1)
  have hc₀_ne : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  let α : Fin n → K := fun m ↦ c₀⁻¹ * L₀.coeff (Finsupp.single m 1)
  have hL_eq : MvPolynomial.C c₀⁻¹ * L₀ = linearForm i₀ α := by
    ext m
    rw [MvPolynomial.coeff_C_mul, linearForm, MvPolynomial.coeff_add, MvPolynomial.coeff_X,
      MvPolynomial.coeff_sum]
    by_cases hm : m = Finsupp.single i₀ 1
    · subst hm
      rw [if_pos rfl]
      have hsum0 : ∑ x ∈ Finset.univ.erase i₀,
          (MvPolynomial.C (α x) * MvPolynomial.X x).coeff (Finsupp.single i₀ 1) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne : x ≠ i₀ := Finset.ne_of_mem_erase hx
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hsing : Finsupp.single x 1 ≠ Finsupp.single i₀ 1 := fun h ↦
          hne (by have := congrArg (fun f : Fin n →₀ ℕ ↦ f x) h; simp [hne] at this)
        rw [ite_eq_right (fun h ↦ absurd h hsing), mul_zero]
      rw [hsum0, add_zero, inv_mul_cancel₀ hc₀_ne]
    · rw [ite_eq_right (fun h ↦ absurd h.symm hm), zero_add]
      by_cases hsing : ∃ j : Fin n, m = Finsupp.single j 1
      · rcases hsing with ⟨j, rfl⟩
        have hj : j ≠ i₀ := fun h ↦ hm (by rw [h])
        rw [Finset.sum_eq_single j]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_pos rfl, mul_one]
        · intro x _ hxj
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hs : Finsupp.single x 1 ≠ Finsupp.single j 1 := fun h ↦
            hxj (by have := congrArg (fun f : Fin n →₀ ℕ ↦ f x) h; simp [hxj] at this)
          rw [ite_eq_right (fun h ↦ absurd h hs), mul_zero]
        · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      · have hsum0 : ∑ x ∈ Finset.univ.erase i₀,
            (MvPolynomial.C (α x) * MvPolynomial.X x).coeff m = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          rw [ite_eq_right (fun h ↦ hsing ⟨x, h.symm⟩), mul_zero]
        rw [hsum0]
        by_contra hc
        have hLc : L₀.coeff m ≠ 0 := right_ne_zero_of_mul hc
        have hmdeg : m.sum (fun _ k ↦ k) = 1 := by
          rw [← weight_one_eq_sum]; exact hL₀_hom hLc
        have hne0 : m ≠ 0 := fun h ↦ by simp [h] at hmdeg
        obtain ⟨j, hj⟩ : ∃ j : Fin n, m j ≠ 0 := by
          by_contra h; push Not at h; exact hne0 (Finsupp.ext h)
        apply hsing
        refine ⟨j, Finsupp.ext fun x ↦ ?_⟩
        have hle := Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hj)
        change m j ≤ m.sum (fun _ k ↦ k) at hle
        by_cases hxj : x = j
        · subst hxj; simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_apply, ite_eq_right (fun h : j = x ↦ absurd h.symm hxj)]
          by_contra hmx
          have hsub : ({j, x} : Finset (Fin n)) ⊆ m.support := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact Finsupp.mem_support_iff.mpr hj
            · exact Finsupp.mem_support_iff.mpr hmx
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ m i) hsub
            (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair (Ne.symm hxj)] at h2
          change m j + m x ≤ m.sum (fun _ k ↦ k) at h2
          have hmx_pos : 1 ≤ m x := Nat.pos_of_ne_zero hmx
          have hj_pos : 1 ≤ m j := Nat.pos_of_ne_zero hj
          omega
  have hL_dvd : linearForm i₀ α ∣ P := by
    rcases hL₀_dvd with ⟨Q, rfl⟩
    refine ⟨MvPolynomial.C c₀ * Q, ?_⟩
    rw [← hL_eq]
    calc L₀ * Q = (MvPolynomial.C c₀⁻¹ * MvPolynomial.C c₀) * (L₀ * Q) := by
          rw [← map_mul, inv_mul_cancel₀ hc₀_ne, map_one, one_mul]
      _ = (MvPolynomial.C c₀⁻¹ * L₀) * (MvPolynomial.C c₀ * Q) := by ring
  -- Extract maximal multiplicity a ∈ {1, 2, 3}
  by_cases h3 : (linearForm i₀ α) ^ 3 ∣ P
  · rcases h3 with ⟨R, hR⟩
    refine ⟨i₀, α, 3, R, by omega, by omega, hR, fun hLR ↦ ?_⟩
    rcases hLR with ⟨Q, rfl⟩
    have h4 : P = (linearForm i₀ α) ^ 4 * Q := by rw [hR]; ring
    have h4_ne : (linearForm i₀ α) ^ 4 * Q ≠ 0 := h4 ▸ hP_ne
    have ⟨_, _, hsum⟩ := isHomogeneous_of_mul_isHomogeneous h4_ne (h4 ▸ hP_hom)
    have hL4_hom : ((linearForm i₀ α) ^ 4).IsHomogeneous 4 := by
      simpa using (linearForm_isHomogeneous i₀ α).pow 4
    have hL4_ne : (linearForm i₀ α) ^ 4 ≠ 0 := pow_ne_zero 4 (linearForm_ne_zero i₀ α)
    have hdeg4 := hL4_hom.totalDegree hL4_ne
    omega
  · by_cases h2 : (linearForm i₀ α) ^ 2 ∣ P
    · rcases h2 with ⟨R, hR⟩
      refine ⟨i₀, α, 2, R, by omega, by omega, hR, fun ⟨Q, hQ⟩ ↦ h3 ⟨Q, ?_⟩⟩
      rw [hR, hQ]; ring
    · rcases hL_dvd with ⟨R, hR⟩
      refine ⟨i₀, α, 1, R, by omega, by omega, by simpa using hR, fun ⟨Q, hQ⟩ ↦ h2 ⟨Q, ?_⟩⟩
      rw [hR, hQ]; ring

end LinearFactorization

/-! ## Section 4: Coefficientwise Derivations, Unified ODE Endgame, and Assembly -/

section ODEEndgame

/-- Coefficientwise derivation on `MvPolynomial (Fin n) L` induced by `D : Derivation E L L`. -/
private noncomputable def polyDeriv {E L : Type*} [CommRing E] [CommRing L] [Algebra E L] {n : ℕ}
    (D : Derivation E L L) : Derivation E (MvPolynomial (Fin n) L) (MvPolynomial (Fin n) L) :=
  let D_C : Derivation E L (MvPolynomial (Fin n) L) :=
    (Algebra.linearMap L (MvPolynomial (Fin n) L)).compDer D
  let g : L →ₐ[E] TrivSqZeroExt (MvPolynomial (Fin n) L) (MvPolynomial (Fin n) L) :=
    derivToTrivSqZeroExt D_C
  let φ_ring : MvPolynomial (Fin n) L →+*
      TrivSqZeroExt (MvPolynomial (Fin n) L) (MvPolynomial (Fin n) L) :=
    MvPolynomial.eval₂Hom g.toRingHom (fun i ↦ TrivSqZeroExt.inl (MvPolynomial.X i))
  let φ : MvPolynomial (Fin n) L →ₐ[E]
      TrivSqZeroExt (MvPolynomial (Fin n) L) (MvPolynomial (Fin n) L) :=
    { φ_ring with
      commutes' := fun r ↦ by
        change MvPolynomial.eval₂Hom g.toRingHom _ (MvPolynomial.C (algebraMap E L r)) = _
        rw [MvPolynomial.eval₂Hom_C]
        exact g.commutes r }
  derivOfTrivSqZeroExt φ fun p ↦ by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, TrivSqZeroExt.fst_add, hp, hq, map_add]
    | monomial m c =>
      rw [MvPolynomial.monomial_eq, map_mul, TrivSqZeroExt.fst_mul, map_finsuppProd]
      have hC : (φ (MvPolynomial.C c)).fst = MvPolynomial.C c := by
        have h1 : φ (MvPolynomial.C c) = g c := MvPolynomial.eval₂Hom_C _ _ c
        rw [h1]
        exact fst_derivToTrivSqZeroExt D_C c
      have hX : ∀ i : Fin n, (φ (MvPolynomial.X i)).fst = MvPolynomial.X i := fun i ↦ by
        change (MvPolynomial.eval₂Hom g.toRingHom _ (MvPolynomial.X i)).fst = MvPolynomial.X i
        simp
      have hprod : (m.prod fun i k ↦ φ (MvPolynomial.X i ^ k)).fst =
          m.prod fun i k ↦ MvPolynomial.X i ^ k := by
        rw [Finsupp.prod, Finsupp.prod]
        induction m.support using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, TrivSqZeroExt.fst_mul,
            map_pow, TrivSqZeroExt.fst_pow, hX a, ih]
      rw [hC, hprod]
      rfl

private theorem polyDeriv_C {E L : Type*} [CommRing E] [CommRing L] [Algebra E L] {n : ℕ}
    (D : Derivation E L L) (c : L) :
    polyDeriv (n := n) D (MvPolynomial.C c) = MvPolynomial.C (D c) := by
  let D_C : Derivation E L (MvPolynomial (Fin n) L) :=
    (Algebra.linearMap L (MvPolynomial (Fin n) L)).compDer D
  have h1 : MvPolynomial.eval₂Hom (derivToTrivSqZeroExt D_C).toRingHom
      (fun i : Fin n ↦ TrivSqZeroExt.inl (MvPolynomial.X i)) (MvPolynomial.C c) =
      derivToTrivSqZeroExt D_C c := MvPolynomial.eval₂Hom_C _ _ c
  change (MvPolynomial.eval₂Hom (derivToTrivSqZeroExt D_C).toRingHom
      (fun i : Fin n ↦ TrivSqZeroExt.inl (MvPolynomial.X i)) (MvPolynomial.C c)).snd =
      MvPolynomial.C (D c)
  rw [h1, snd_derivToTrivSqZeroExt]
  rfl

private theorem polyDeriv_X {E L : Type*} [CommRing E] [CommRing L] [Algebra E L] {n : ℕ}
    (D : Derivation E L L) (i : Fin n) :
    polyDeriv (n := n) D (MvPolynomial.X i) = 0 := by
  let D_C : Derivation E L (MvPolynomial (Fin n) L) :=
    (Algebra.linearMap L (MvPolynomial (Fin n) L)).compDer D
  change (MvPolynomial.eval₂Hom (derivToTrivSqZeroExt D_C).toRingHom
    (fun j : Fin n ↦ TrivSqZeroExt.inl (MvPolynomial.X j)) (MvPolynomial.X i)).snd = 0
  simp

private theorem polyDeriv_linearForm {E L : Type*} [CommRing E] [CommRing L] [Algebra E L] {n : ℕ}
    (D : Derivation E L L) (i₀ : Fin n) (α : Fin n → L) :
    polyDeriv D (linearForm i₀ α) =
      ∑ m ∈ Finset.univ.erase i₀, MvPolynomial.C (D (α m)) * MvPolynomial.X m := by
  rw [linearForm, map_add, polyDeriv_X, zero_add, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [(polyDeriv D).leibniz, polyDeriv_X, smul_zero, zero_add, polyDeriv_C, smul_eq_mul, mul_comm]

/-- Generic hyperplane substitution `v_i ↦ v_i` (`i < n'`), `v_{n'} ↦ ∑_j t_j v_j`. -/
private noncomputable def hyperSub {E : Type*} [CommRing E] (A : Type*) [CommRing A] [Algebra E A]
    {n' : ℕ} (t : Fin n' → A) : MvPolynomial (Fin (n' + 1)) E →ₐ[E] MvPolynomial (Fin n') A :=
  MvPolynomial.aeval fun i : Fin (n' + 1) ↦
    if hi : i.val < n' then MvPolynomial.X ⟨i.val, hi⟩
    else ∑ j : Fin n', MvPolynomial.C (t j) * MvPolynomial.X j

/-- Chain rule: `polyDeriv (D k) (hyperSub L t F) = X k * hyperSub L t (pderiv (Fin.last n') F)`
whenever `D k (t j) = δ_{j, k}`. -/
private theorem polyDeriv_hyperSub {E L : Type*} [CommRing E] [CommRing L] [Algebra E L] {n' : ℕ}
    (D : Derivation E L L) (t : Fin n' → L) (k : Fin n')
    (ht : ∀ j : Fin n', D (t j) = if j = k then 1 else 0)
    (F : MvPolynomial (Fin (n' + 1)) E) :
    polyDeriv D (hyperSub L t F) =
      MvPolynomial.X k * hyperSub L t (MvPolynomial.pderiv (Fin.last n') F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    have h1 : hyperSub L t (MvPolynomial.C r) = MvPolynomial.C (algebraMap E L r) := by
      simp [hyperSub]
    rw [h1, polyDeriv_C, D.map_algebraMap, map_zero, MvPolynomial.pderiv_C, map_zero, mul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p i ih =>
    rw [map_mul, (polyDeriv D).leibniz, ih, Derivation.leibniz, map_add, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    by_cases hi : i.val < n'
    · have hi_ne : i ≠ Fin.last n' := fun h ↦ by simp [h] at hi
      have hX : hyperSub L t (MvPolynomial.X (R := E) i) = MvPolynomial.X ⟨i.val, hi⟩ := by
        simp [hyperSub, hi]
      rw [hX, polyDeriv_X, mul_zero, zero_add, MvPolynomial.pderiv_X_of_ne (R := E) hi_ne, map_zero,
        mul_zero, zero_add]
      ring
    · have hi_eq : i = Fin.last n' := Fin.ext (by simp [Fin.last]; omega)
      subst hi_eq
      have hX : hyperSub L t (MvPolynomial.X (R := E) (Fin.last n')) =
          ∑ j : Fin n', MvPolynomial.C (t j) * MvPolynomial.X j := by
        simp [hyperSub]
      have hDX : polyDeriv D (hyperSub L t (MvPolynomial.X (R := E) (Fin.last n'))) = MvPolynomial.X k := by
        rw [hX, map_sum]
        rw [Finset.sum_eq_single k]
        · rw [(polyDeriv D).leibniz, polyDeriv_X, smul_zero, zero_add, polyDeriv_C, ht k]
          simp
        · intro j _ hjk
          rw [(polyDeriv D).leibniz, polyDeriv_X, smul_zero, zero_add, polyDeriv_C, ht j,
            ite_eq_right (fun h ↦ absurd h hjk), map_zero, smul_zero]
        · intro h; exfalso; exact h (Finset.mem_univ k)
      rw [hDX, MvPolynomial.pderiv_X_self (R := E), map_one, mul_one]
      ring

/-- Homogeneity of `hyperSub L t F` when `F.IsHomogeneous d`. -/
private theorem hyperSub_isHomogeneous {E L : Type*} [CommRing E] [CommRing L] [Algebra E L]
    {n' d : ℕ} (t : Fin n' → L) {F : MvPolynomial (Fin (n' + 1)) E} (hF : F.IsHomogeneous d) :
    (hyperSub L t F).IsHomogeneous d := by
  have hgen : ∀ i : Fin (n' + 1), (hyperSub L t (MvPolynomial.X (R := E) i)).IsHomogeneous 1 := by
    intro i
    by_cases hi : i.val < n'
    · have hX : hyperSub L t (MvPolynomial.X (R := E) i) =
          (MvPolynomial.X ⟨i.val, hi⟩ : MvPolynomial (Fin n') L) := by
        simp [hyperSub, hi]
      rw [hX]
      exact MvPolynomial.isHomogeneous_X (σ := Fin n') L ⟨i.val, hi⟩
    · have hX : hyperSub L t (MvPolynomial.X (R := E) i) =
          ∑ j : Fin n', MvPolynomial.C (t j) * (MvPolynomial.X j : MvPolynomial (Fin n') L) := by
        simp [hyperSub, hi]
      rw [hX]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
      have hC : (MvPolynomial.C (t j) : MvPolynomial (Fin n') L).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C (Fin n') (t j)
      have hXj : (MvPolynomial.X j : MvPolynomial (Fin n') L).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X (σ := Fin n') L j
      simpa using hC.mul hXj
  have heq : F = ∑ m ∈ F.support, MvPolynomial.monomial m (F.coeff m) := F.as_sum
  rw [heq, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hdeg : m.sum (fun _ k ↦ k) = d := by
    rw [← weight_one_eq_sum]; exact hF (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    map_finsuppProd]
  have hprod : (m.prod fun i k ↦ (hyperSub L t (MvPolynomial.X (R := E) i)) ^ k).IsHomogeneous d := by
    rw [← hdeg, Finsupp.prod, Finsupp.sum]
    clear hdeg hm heq hF
    induction m.support using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one (Fin n') L
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_pow : ((hyperSub L t (MvPolynomial.X (R := E) a)) ^ (m a)).IsHomogeneous (m a) := by
        simpa using (hgen a).pow (m a)
      exact ha_pow.mul ih
  have hC : (algebraMap E (MvPolynomial (Fin n') L) (F.coeff m)).IsHomogeneous 0 := by
    change (MvPolynomial.C (algebraMap E L (F.coeff m))).IsHomogeneous 0
    exact MvPolynomial.isHomogeneous_C (Fin n') _
  simpa using hC.mul hprod

/-- Nonvanishing of `hyperSub` on a nonzero polynomial `F ∈ E[v_0, ..., v_{n'}]` (`n' ≥ 1`). -/
private theorem hyperSub_ne_zero {E : Type*} [Field E] [CharZero E] {n' : ℕ} (hn' : 1 ≤ n')
    (F : MvPolynomial (Fin (n' + 1)) E) (hF : F ≠ 0) :
    hyperSub (MvPolynomial (Fin n') E) MvPolynomial.X F ≠ 0 := by
  intro h0
  apply hF
  have hX0F : MvPolynomial.X (0 : Fin (n' + 1)) * F = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases hx0 : x 0 = 0
    · rw [hx0, zero_mul]
    · suffices MvPolynomial.eval x F = 0 by rw [this, mul_zero]
      let i0 : Fin n' := ⟨0, by omega⟩
      let t_val : Fin n' → E := fun j ↦ if j = i0 then x (Fin.last n') / x 0 else 0
      let v_val : Fin n' → E := fun j ↦ x j.castSucc
      have h1 := congrArg (MvPolynomial.eval₂ (MvPolynomial.eval t_val) v_val) h0
      rw [MvPolynomial.eval₂_zero] at h1
      have h2 : MvPolynomial.eval₂ (MvPolynomial.eval t_val) v_val
          (hyperSub (MvPolynomial (Fin n') E) MvPolynomial.X F) = MvPolynomial.eval x F := by
        let φ : MvPolynomial (Fin (n' + 1)) E →+* E :=
          (MvPolynomial.eval₂Hom (MvPolynomial.eval t_val) v_val).comp
            (hyperSub (MvPolynomial (Fin n') E) MvPolynomial.X).toRingHom
        have hφ : φ = MvPolynomial.eval x := by
          apply MvPolynomial.ringHom_ext
          · intro r; simp [φ, hyperSub]
          · intro i
            simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              hyperSub, MvPolynomial.aeval_X, MvPolynomial.eval_X]
            split_ifs with hi
            · simp [v_val, Fin.castSucc]
            · have hi_eq : i = Fin.last n' := Fin.ext (by simp [Fin.last]; omega)
              subst hi_eq
              rw [map_sum, Finset.sum_eq_single i0]
              · simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_X,
                  MvPolynomial.eval₂Hom_X', t_val, ite_true, v_val]
                change x (Fin.last n') / x 0 * x 0 = x (Fin.last n')
                exact div_mul_cancel₀ _ hx0
              · intro j _ hji
                simp [t_val, hji]
              · intro h; exfalso; exact h (Finset.mem_univ i0)
        exact RingHom.congr_fun hφ F
      exact h2.symm.trans h1
  exact (mul_eq_zero.mp hX0F).resolve_left (MvPolynomial.X_ne_zero _)

/-- Case 1 (`λ = 0`) of the ODE endgame: if every `α r` (`r ≠ i₀`) lies in `E`, then the lifted
linear form `linearForm i₀.castSucc c_E` divides `F` in `E[v_0, ..., v_{n'}]`. -/
private theorem ode_case_zero {E L : Type*} [Field E] [CharZero E] [Field L] {n' : ℕ}
    [Algebra E L] [Algebra (FractionRing (MvPolynomial (Fin n') E)) L]
    [IsScalarTower E (FractionRing (MvPolynomial (Fin n') E)) L]
    (F : MvPolynomial (Fin (n' + 1)) E)
    (i₀ k₀ : Fin n') (hk₀ : k₀ ≠ i₀)
    (α : Fin n' → L) (c_E : Fin (n' + 1) → E)
    (hc_last : c_E (Fin.last n') = 0)
    (hc_spec : ∀ r : Fin n', r ≠ i₀ → α r = algebraMap E L (c_E r.castSucc))
    (hL_dvd_P : linearForm i₀ α ∣
      hyperSub L (fun j ↦ algebraMap (FractionRing (MvPolynomial (Fin n') E)) L
        (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E))
          (MvPolynomial.X j))) F) :
    linearForm i₀.castSucc c_E ∣ F := by
  let t_L : Fin n' → L := fun j ↦ algebraMap (FractionRing (MvPolynomial (Fin n') E)) L
    (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E)) (MvPolynomial.X j))
  let L_L : MvPolynomial (Fin n') L := linearForm i₀ α
  let L_E : MvPolynomial (Fin (n' + 1)) E := linearForm i₀.castSucc c_E
  let H : MvPolynomial (Fin (n' + 1)) E := linearSubst i₀.castSucc c_E F
  have hLE_sub : hyperSub L t_L L_E = L_L := by
    simp only [L_E, L_L, linearForm, map_add, map_sum, map_mul, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
    have hX0 : hyperSub L t_L (MvPolynomial.X (R := E) i₀.castSucc) = MvPolynomial.X i₀ := by
      simp [hyperSub]
    rw [hX0]
    congr 1
    rw [← Finset.sum_subset (s₁ := (Finset.univ.erase i₀).image Fin.castSucc)
      (fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hr (Fin.castSucc_injective _ h),
          Finset.mem_univ _⟩)
      (fun x hx hnot ↦ by
        have hlast : x = Fin.last n' := by
          by_contra hne
          have hlt : x.val < n' := by
            have := x.isLt; have : x.val ≠ n' := fun h ↦ hne (Fin.ext h); omega
          have hne_i₀ : (⟨x.val, hlt⟩ : Fin n') ≠ i₀ := fun h ↦
            Finset.ne_of_mem_erase hx (Fin.ext (by simpa using congrArg Fin.val h))
          exact hnot (Finset.mem_image.mpr ⟨⟨x.val, hlt⟩,
            Finset.mem_erase.mpr ⟨hne_i₀, Finset.mem_univ _⟩, Fin.ext rfl⟩)
        subst hlast
        simp [hc_last])]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hne : r ≠ i₀ := Finset.ne_of_mem_erase hr
    change MvPolynomial.C (algebraMap E L (c_E r.castSucc)) *
      hyperSub L t_L (MvPolynomial.X (R := E) r.castSucc) = MvPolynomial.C (α r) * MvPolynomial.X r
    rw [← hc_spec r hne]
    simp [hyperSub]
  have hL_dvd_H : L_L ∣ hyperSub L t_L H := by
    have h1 : L_L ∣ hyperSub L t_L (F - H) := by
      rw [← hLE_sub]
      exact map_dvd (hyperSub L t_L) (linearForm_dvd_sub_linearSubst i₀.castSucc c_E F)
    rw [map_sub] at h1
    have := dvd_sub (show L_L ∣ hyperSub L t_L F from hL_dvd_P) h1
    simpa using this
  have hsubst0 : linearSubst i₀ α (hyperSub L t_L H) = 0 :=
    (linearForm_dvd_iff i₀ α _).mp hL_dvd_H
  let α_R : Fin n' → MvPolynomial (Fin n') E := fun r ↦ MvPolynomial.C (c_E r.castSucc)
  let fRL : MvPolynomial (Fin n') E →+* L :=
    (algebraMap (FractionRing (MvPolynomial (Fin n') E)) L).comp
      (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E)))
  have hfRL_inj : Function.Injective fRL :=
    (algebraMap (FractionRing (MvPolynomial (Fin n') E)) L).injective.comp
      (IsFractionRing.injective (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E)))
  have hfRL_C : ∀ r : E, fRL (MvPolynomial.C r) = algebraMap E L r := fun r ↦ by
    change algebraMap (FractionRing (MvPolynomial (Fin n') E)) L
      (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E))
        (algebraMap E (MvPolynomial (Fin n') E) r)) = algebraMap E L r
    rw [← IsScalarTower.algebraMap_apply E (MvPolynomial (Fin n') E),
      ← IsScalarTower.algebraMap_apply E (FractionRing (MvPolynomial (Fin n') E)) L]
  have hmap_subst : MvPolynomial.map fRL
      (linearSubst i₀ α_R (hyperSub (MvPolynomial (Fin n') E) MvPolynomial.X H)) =
      linearSubst i₀ α (hyperSub L t_L H) := by
    let φ₁ : MvPolynomial (Fin (n' + 1)) E →+* MvPolynomial (Fin n') L :=
      (MvPolynomial.map fRL).comp
        ((linearSubst i₀ α_R).toRingHom.comp (hyperSub (MvPolynomial (Fin n') E) MvPolynomial.X).toRingHom)
    let φ₂ : MvPolynomial (Fin (n' + 1)) E →+* MvPolynomial (Fin n') L :=
      (linearSubst i₀ α).toRingHom.comp (hyperSub L t_L).toRingHom
    have hφ : φ₁ = φ₂ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          hyperSub, MvPolynomial.aeval_C]
        change MvPolynomial.map fRL (linearSubst i₀ α_R (MvPolynomial.C (MvPolynomial.C r))) =
          linearSubst i₀ α (MvPolynomial.C (algebraMap E L r))
        simp [linearSubst, hfRL_C]
      · intro i
        simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          hyperSub, MvPolynomial.aeval_X]
        split_ifs with hi
        · simp only [linearSubst, MvPolynomial.aeval_X]
          split_ifs with hji
          · simp only [map_neg, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
            congr 1
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [hc_spec r (Finset.ne_of_mem_erase hr)]
            simp [α_R, hfRL_C]
          · simp
        · simp only [map_sum, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, linearSubst,
            MvPolynomial.aeval_X, t_L]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hji
          · simp only [map_neg, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
              MvPolynomial.algebraMap_eq]
            congr 1
            congr 1
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [hc_spec r (Finset.ne_of_mem_erase hr)]
            simp [α_R, hfRL_C]
          · simp [MvPolynomial.algebraMap_eq, fRL]
    exact RingHom.congr_fun hφ H
  have hR0 : linearSubst i₀ α_R (hyperSub (MvPolynomial (Fin n') E) MvPolynomial.X H) = 0 :=
    MvPolynomial.map_injective fRL hfRL_inj (by rw [hmap_subst, hsubst0, map_zero])
  have hH_zero : H = 0 := by
    have hXkH : MvPolynomial.X k₀.castSucc * H = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, MvPolynomial.eval_X, map_zero]
      by_cases hxk : x k₀.castSucc = 0
      · rw [hxk, zero_mul]
      · suffices MvPolynomial.eval x H = 0 by rw [this, mul_zero]
        let t_val : Fin n' → E := fun j ↦
          if j = k₀ then x (Fin.last n') / x k₀.castSucc else 0
        let v_val : Fin n' → E := fun j ↦ x j.castSucc
        have h1 := congrArg (MvPolynomial.eval₂ (MvPolynomial.eval t_val) v_val) hR0
        rw [MvPolynomial.eval₂_zero] at h1
        have hH_indep : MvPolynomial.eval x H =
            MvPolynomial.eval (Function.update x i₀.castSucc
              (- ∑ r ∈ Finset.univ.erase i₀, c_E r.castSucc * x r.castSucc)) H := by
          have hidemp := linearSubst_idemp i₀.castSucc c_E F
          conv_lhs => rw [show H = linearSubst i₀.castSucc c_E H from hidemp.symm]
          conv_rhs => rw [show H = linearSubst i₀.castSucc c_E H from hidemp.symm]
          let ψ₁ := (MvPolynomial.eval x).comp (linearSubst i₀.castSucc c_E).toRingHom
          let ψ₂ := (MvPolynomial.eval (Function.update x i₀.castSucc
            (- ∑ r ∈ Finset.univ.erase i₀, c_E r.castSucc * x r.castSucc))).comp
            (linearSubst i₀.castSucc c_E).toRingHom
          have hψ : ψ₁ = ψ₂ := by
            apply MvPolynomial.ringHom_ext
            · intro r; simp [ψ₁, ψ₂]
            · intro j
              simp only [ψ₁, ψ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                linearSubst, MvPolynomial.aeval_X]
              split_ifs with hj
              · simp only [map_neg, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
                congr 1
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                simp [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
              · simp [Function.update_of_ne hj]
          exact RingHom.congr_fun hψ H
        rw [hH_indep]
        have h2 : MvPolynomial.eval₂ (MvPolynomial.eval t_val) v_val
            (linearSubst i₀ α_R (hyperSub (MvPolynomial (Fin n') E) MvPolynomial.X H)) =
            MvPolynomial.eval (Function.update x i₀.castSucc
              (- ∑ r ∈ Finset.univ.erase i₀, c_E r.castSucc * x r.castSucc)) H := by
          let φ := (MvPolynomial.eval₂Hom (MvPolynomial.eval t_val) v_val).comp
            ((linearSubst i₀ α_R).toRingHom.comp
              (hyperSub (E := E) (MvPolynomial (Fin n') E) (MvPolynomial.X (R := E))).toRingHom)
          have hφ : φ = MvPolynomial.eval (Function.update x i₀.castSucc
              (- ∑ r ∈ Finset.univ.erase i₀, c_E r.castSucc * x r.castSucc)) := by
            apply MvPolynomial.ringHom_ext
            · intro r; simp [φ, hyperSub]
            · intro i
              simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                hyperSub, MvPolynomial.aeval_X, MvPolynomial.eval_X]
              split_ifs with hi
              · simp only [linearSubst, MvPolynomial.aeval_X]
                split_ifs with hji
                · have hi_eq : i = i₀.castSucc := Fin.ext (by simpa using congrArg Fin.val hji)
                  subst hi_eq
                  simp only [map_neg, map_sum, map_mul, MvPolynomial.eval₂Hom_C,
                    MvPolynomial.eval_C, MvPolynomial.eval₂Hom_X', α_R, v_val,
                    Function.update_self]
                · have hi_ne : i ≠ i₀.castSucc := fun h ↦
                    hji (Fin.ext (by simpa using congrArg Fin.val h))
                  rw [Function.update_of_ne hi_ne]
                  simp [v_val]
              · have hi_eq : i = Fin.last n' := Fin.ext (by simp [Fin.last]; omega)
                subst hi_eq
                have hlast_ne : Fin.last n' ≠ i₀.castSucc := Fin.ne_of_gt i₀.isLt
                rw [Function.update_of_ne hlast_ne, map_sum, map_sum, Finset.sum_eq_single k₀]
                · simp only [map_mul, linearSubst, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
                    ite_eq_right (fun h ↦ absurd h hk₀), MvPolynomial.algebraMap_eq,
                    MvPolynomial.eval₂Hom_C, MvPolynomial.eval_X, MvPolynomial.eval₂Hom_X',
                    t_val, ite_true, v_val]
                  exact div_mul_cancel₀ _ hxk
                · intro j _ hjk
                  simp only [map_mul, linearSubst, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
                    MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_X,
                    t_val, ite_eq_right (fun h ↦ absurd h hjk), zero_mul]
                · intro h; exfalso; exact h (Finset.mem_univ k₀)
          exact RingHom.congr_fun hφ H
        exact h2.symm.trans h1
    exact (mul_eq_zero.mp hXkH).resolve_left (MvPolynomial.X_ne_zero _)
  exact (linearForm_dvd_iff i₀.castSucc c_E F).mpr hH_zero

/-- Case 2 (`λ ≠ 0`) of the ODE endgame: if `u = t_{i₀} + c_{i₀}` and `u * α m = t_m + c_m`,
then `linearForm (Fin.last n') c_E` divides `F` in `E[v_0, ..., v_{n'}]`. -/
private theorem ode_case_nonzero {E L : Type*} [Field E] [CharZero E] [Field L] {n' : ℕ}
    [Algebra E L] [Algebra (FractionRing (MvPolynomial (Fin n') E)) L]
    [IsScalarTower E (FractionRing (MvPolynomial (Fin n') E)) L]
    (F : MvPolynomial (Fin (n' + 1)) E) (hF_hom : F.IsHomogeneous 3)
    (i₀ k₀ : Fin n') (hk₀ : k₀ ≠ i₀)
    (α : Fin n' → L) (u : L) (c_E : Fin (n' + 1) → E)
    (hu_eq : u = algebraMap (FractionRing (MvPolynomial (Fin n') E)) L
      (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E))
        (MvPolynomial.X i₀)) + algebraMap E L (c_E i₀.castSucc))
    (huα_eq : ∀ m : Fin n', m ≠ i₀ →
      u * α m = algebraMap (FractionRing (MvPolynomial (Fin n') E)) L
        (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E))
          (MvPolynomial.X m)) + algebraMap E L (c_E m.castSucc))
    (hL_dvd_P : linearForm i₀ α ∣
      hyperSub L (fun j ↦ algebraMap (FractionRing (MvPolynomial (Fin n') E)) L
        (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E))
          (MvPolynomial.X j))) F) :
    linearForm (Fin.last n') c_E ∣ F := by
  let t_L : Fin n' → L := fun j ↦ algebraMap (FractionRing (MvPolynomial (Fin n') E)) L
    (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E)) (MvPolynomial.X j))
  let L_L : MvPolynomial (Fin n') L := linearForm i₀ α
  let L_E : MvPolynomial (Fin (n' + 1)) E := linearForm (Fin.last n') c_E
  let H : MvPolynomial (Fin (n' + 1)) E := linearSubst (Fin.last n') c_E F
  have hH_hom : H.IsHomogeneous 3 := linearSubst_isHomogeneous (Fin.last n') c_E hF_hom
  have hLE_sub : hyperSub L t_L L_E = MvPolynomial.C u * L_L := by
    simp only [L_E, L_L, linearForm, map_add, map_sum, map_mul, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
    have hXlast : hyperSub L t_L (MvPolynomial.X (R := E) (Fin.last n')) =
        ∑ j : Fin n', MvPolynomial.C (t_L j) * MvPolynomial.X j := by simp [hyperSub]
    rw [hXlast]
    have hsum_cast : ∑ m ∈ Finset.univ.erase (Fin.last n'),
        MvPolynomial.C (algebraMap E L (c_E m)) * hyperSub L t_L (MvPolynomial.X (R := E) m) =
        ∑ j : Fin n', MvPolynomial.C (algebraMap E L (c_E j.castSucc)) * MvPolynomial.X j := by
      rw [show Finset.univ.erase (Fin.last n') = Finset.univ.image Fin.castSucc by
        ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
          true_and]
        constructor
        · intro hx
          have hlt : x.val < n' := by
            have := x.isLt; have : x.val ≠ n' := fun h ↦ hx (Fin.ext h); omega
          exact ⟨⟨x.val, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact Fin.ne_of_lt j.isLt]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [hyperSub]
    have hcastE : ∀ r : E, algebraMap E (MvPolynomial (Fin n') L) r =
        MvPolynomial.C (algebraMap E L r) := fun _ ↦ rfl
    simp_rw [hcastE]
    rw [hsum_cast, ← Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    · rw [hu_eq, map_add, add_mul]; rfl
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m ≠ i₀ := Finset.ne_of_mem_erase hm
      rw [← mul_assoc, ← map_mul, huα_eq m hne, map_add, add_mul]; rfl
  have hL_dvd_H : L_L ∣ hyperSub L t_L H := by
    have h1 : MvPolynomial.C u * L_L ∣ hyperSub L t_L (F - H) := by
      rw [← hLE_sub]
      exact map_dvd (hyperSub L t_L) (linearForm_dvd_sub_linearSubst (Fin.last n') c_E F)
    have h1' : L_L ∣ hyperSub L t_L F - hyperSub L t_L H := by
      rw [← map_sub]; exact dvd_trans (dvd_mul_left L_L _) h1
    have := dvd_sub (show L_L ∣ hyperSub L t_L F from hL_dvd_P) h1'
    simpa using this
  have hsubst0 : linearSubst i₀ α (hyperSub L t_L H) = 0 :=
    (linearForm_dvd_iff i₀ α _).mp hL_dvd_H
  let u_R : MvPolynomial (Fin n') E := MvPolynomial.X i₀ + MvPolynomial.C (c_E i₀.castSucc)
  let v_R : Fin n' → MvPolynomial (Fin n') E := fun m ↦
    MvPolynomial.X m + MvPolynomial.C (c_E m.castSucc)
  let evalR : MvPolynomial (Fin (n' + 1)) E →ₐ[E] MvPolynomial (Fin n') (MvPolynomial (Fin n') E) :=
    MvPolynomial.aeval fun i : Fin (n' + 1) ↦
      if hi : i.val < n' then
        if (⟨i.val, hi⟩ : Fin n') = i₀ then
          - ∑ m ∈ Finset.univ.erase i₀, MvPolynomial.C (v_R m) * MvPolynomial.X m
        else MvPolynomial.C u_R * MvPolynomial.X ⟨i.val, hi⟩
      else 0
  let fRL : MvPolynomial (Fin n') E →+* L :=
    (algebraMap (FractionRing (MvPolynomial (Fin n') E)) L).comp
      (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E)))
  have hfRL_inj : Function.Injective fRL :=
    (algebraMap (FractionRing (MvPolynomial (Fin n') E)) L).injective.comp
      (IsFractionRing.injective (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E)))
  have hfRL_C : ∀ r : E, fRL (MvPolynomial.C r) = algebraMap E L r := fun r ↦ by
    change algebraMap (FractionRing (MvPolynomial (Fin n') E)) L
      (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E))
        (algebraMap E (MvPolynomial (Fin n') E) r)) = algebraMap E L r
    rw [← IsScalarTower.algebraMap_apply E (MvPolynomial (Fin n') E),
      ← IsScalarTower.algebraMap_apply E (FractionRing (MvPolynomial (Fin n') E)) L]
  have hscale : MvPolynomial.map fRL (evalR H) =
      MvPolynomial.C u ^ 3 * linearSubst i₀ α (hyperSub L t_L H) := by
    have hgen : ∀ i : Fin (n' + 1), i ≠ Fin.last n' →
        MvPolynomial.map fRL (evalR (MvPolynomial.X (R := E) i)) =
          MvPolynomial.C u * linearSubst i₀ α (hyperSub L t_L (MvPolynomial.X (R := E) i)) := by
      intro i hi_last
      have hi : i.val < n' := by
        have := i.isLt; have : i.val ≠ n' := fun h ↦ hi_last (Fin.ext h); omega
      simp only [evalR, hyperSub, MvPolynomial.aeval_X, hi, dite_true, linearSubst]
      split_ifs with hji
      · simp only [map_neg, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, mul_neg,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hne : m ≠ i₀ := Finset.ne_of_mem_erase hm
        rw [← mul_assoc, ← map_mul, huα_eq m hne]
        simp only [v_R, map_add, hfRL_C]
        rfl
      · simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
        congr 1
        rw [hu_eq]
        simp only [u_R, map_add, hfRL_C]
        rfl
    have hH_no_last : ∀ m ∈ H.support, m (Fin.last n') = 0 := by
      intro m hm
      have hdeg0 : ∀ q : MvPolynomial (Fin (n' + 1)) E,
          ∀ d ∈ (linearSubst (Fin.last n') c_E q).support, d (Fin.last n') = 0 := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C r =>
          intro d hd
          rw [linearSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
          split_ifs at hd with h
          · subst h; simp
          · exact absurd rfl hd
        | add p₁ p₂ hp₁ hp₂ =>
          intro d hd
          rw [map_add] at hd
          rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
          · exact hp₁ d h
          · exact hp₂ d h
        | mul_X p j ih =>
          intro d hd
          rw [map_mul] at hd
          have hj0 : ∀ e ∈ (linearSubst (Fin.last n') c_E (MvPolynomial.X j)).support,
              e (Fin.last n') = 0 := by
            intro e he
            simp only [linearSubst, MvPolynomial.aeval_X] at he
            split_ifs at he with hj
            · rw [MvPolynomial.support_neg] at he
              obtain ⟨r, hr, hre⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
              have hrne : r ≠ Fin.last n' := Finset.ne_of_mem_erase hr
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul,
                MvPolynomial.coeff_X] at hre
              split_ifs at hre with he'
              · subst he'; rw [Finsupp.single_apply, ite_eq_right (fun h ↦ absurd h hrne)]
              · simp at hre
            · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at he
              split_ifs at he with he'
              · subst he'; rw [Finsupp.single_apply, ite_eq_right (fun h ↦ absurd h hj)]
              · exact absurd rfl he
          obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ :=
            Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
          simp [ih d₁ hd₁, hj0 d₂ hd₂]
      exact hdeg0 F m hm
    conv_lhs => rw [H.as_sum]
    conv_rhs => rw [H.as_sum]
    rw [map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hdeg : m.sum (fun _ k ↦ k) = 3 := by
      rw [← weight_one_eq_sum]; exact hH_hom (MvPolynomial.mem_support_iff.mp hm)
    have hml : m (Fin.last n') = 0 := hH_no_last m hm
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_mul,
      map_finsuppProd, map_finsuppProd, map_finsuppProd, map_finsuppProd]
    have hC_eq : MvPolynomial.map fRL (evalR (MvPolynomial.C (H.coeff m))) =
        linearSubst i₀ α (hyperSub L t_L (MvPolynomial.C (H.coeff m))) := by
      simp only [evalR, hyperSub, MvPolynomial.aeval_C]
      change MvPolynomial.map fRL (MvPolynomial.C (MvPolynomial.C (H.coeff m))) =
        linearSubst i₀ α (MvPolynomial.C (algebraMap E L (H.coeff m)))
      rw [MvPolynomial.map_C, hfRL_C, linearSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [hC_eq]
    have hprod_eq : m.prod (fun i k ↦ MvPolynomial.map fRL (evalR (MvPolynomial.X (R := E) i)) ^ k) =
        MvPolynomial.C u ^ 3 *
          m.prod (fun i k ↦ linearSubst i₀ α (hyperSub L t_L (MvPolynomial.X (R := E) i)) ^ k) := by
      rw [← hdeg, Finsupp.prod, Finsupp.prod, Finsupp.sum]
      have hpow_prod : (MvPolynomial.C u : MvPolynomial (Fin n') L) ^ (∑ i ∈ m.support, m i) =
          ∏ i ∈ m.support, (MvPolynomial.C u : MvPolynomial (Fin n') L) ^ m i :=
        (Finset.prod_pow_eq_pow_sum _ _ _).symm
      rw [hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_last : i ≠ Fin.last n' := fun h ↦ by
        subst h; exact Finsupp.mem_support_iff.mp hi hml
      rw [hgen i hi_last, mul_pow]
    simp_rw [map_pow]
    rw [hprod_eq]
    ring
  have hR0 : evalR H = 0 :=
    MvPolynomial.map_injective fRL hfRL_inj (by rw [hscale, hsubst0, mul_zero, map_zero])
  have hH_zero : H = 0 := by
    have hXkH : MvPolynomial.X k₀.castSucc * H = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, MvPolynomial.eval_X, map_zero]
      by_cases hxk : x k₀.castSucc = 0
      · rw [hxk, zero_mul]
      · suffices MvPolynomial.eval x H = 0 by rw [this, mul_zero]
        let t_val : Fin n' → E := fun j ↦
          if j = i₀ then 1 - c_E i₀.castSucc
          else if j = k₀ then -(x i₀.castSucc / x k₀.castSucc) - c_E k₀.castSucc
          else -c_E j.castSucc
        let v_val : Fin n' → E := fun j ↦ x j.castSucc
        have h1 := congrArg (MvPolynomial.eval₂ (MvPolynomial.eval t_val) v_val) hR0
        rw [MvPolynomial.eval₂_zero] at h1
        have hH_indep : MvPolynomial.eval x H =
            MvPolynomial.eval (Function.update x (Fin.last n') 0) H := by
          have hidemp := linearSubst_idemp (Fin.last n') c_E F
          conv_lhs => rw [show H = linearSubst (Fin.last n') c_E H from hidemp.symm]
          conv_rhs => rw [show H = linearSubst (Fin.last n') c_E H from hidemp.symm]
          let ψ₁ := (MvPolynomial.eval x).comp (linearSubst (Fin.last n') c_E).toRingHom
          let ψ₂ := (MvPolynomial.eval (Function.update x (Fin.last n') 0)).comp
            (linearSubst (Fin.last n') c_E).toRingHom
          have hψ : ψ₁ = ψ₂ := by
            apply MvPolynomial.ringHom_ext
            · intro r; simp [ψ₁, ψ₂]
            · intro j
              simp only [ψ₁, ψ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                linearSubst, MvPolynomial.aeval_X]
              split_ifs with hj
              · simp only [map_neg, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
                congr 1
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                simp [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
              · simp [Function.update_of_ne hj]
          exact RingHom.congr_fun hψ H
        rw [hH_indep]
        have h2 : MvPolynomial.eval₂ (MvPolynomial.eval t_val) v_val (evalR H) =
            MvPolynomial.eval (Function.update x (Fin.last n') 0) H := by
          let φ := (MvPolynomial.eval₂Hom (MvPolynomial.eval t_val) v_val).comp evalR.toRingHom
          have hφ : φ = MvPolynomial.eval (Function.update x (Fin.last n') 0) := by
            apply MvPolynomial.ringHom_ext
            · intro r; simp [φ, evalR]
            · intro i
              simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                evalR, MvPolynomial.aeval_X, MvPolynomial.eval_X]
              split_ifs with hi hji
              · have hi_eq : i = i₀.castSucc := Fin.ext (by simpa using congrArg Fin.val hji)
                subst hi_eq
                rw [Function.update_of_ne (Fin.ne_of_lt i₀.isLt), map_neg, map_sum,
                  Finset.sum_eq_single k₀]
                · simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
                    v_R, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, t_val,
                    ite_eq_right (fun h ↦ absurd h hk₀), ite_true, v_val]
                  have : (-(x i₀.castSucc / x k₀.castSucc) - c_E k₀.castSucc + c_E k₀.castSucc) *
                      x k₀.castSucc = -x i₀.castSucc := by
                    rw [sub_add_cancel, neg_mul, div_mul_cancel₀ _ hxk]
                  rw [this, neg_neg]
                · intro m hm hmk
                  have hmi : m ≠ i₀ := Finset.ne_of_mem_erase hm
                  simp only [map_mul, MvPolynomial.eval₂Hom_C, v_R, map_add, MvPolynomial.eval_X,
                    MvPolynomial.eval_C, t_val, ite_eq_right (fun h ↦ absurd h hmi),
                    ite_eq_right (fun h ↦ absurd h hmk), neg_add_cancel, zero_mul]
                · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ k₀⟩)
              · have hi_ne : i ≠ Fin.last n' := Fin.ne_of_lt hi
                rw [Function.update_of_ne hi_ne]
                simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
                  u_R, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, t_val, ite_true,
                  sub_add_cancel, one_mul, v_val]
                congr 1
              · have hi_eq : i = Fin.last n' := Fin.ext (by simp [Fin.last]; omega)
                subst hi_eq
                simp [Function.update_self]
          exact RingHom.congr_fun hφ H
        exact h2.symm.trans h1
    exact (mul_eq_zero.mp hXkH).resolve_left (MvPolynomial.X_ne_zero _)
  exact (linearForm_dvd_iff (Fin.last n') c_E F).mpr hH_zero

/-- Unified ODE endgame over an abstract algebraic extension `L / E(t_0, ..., t_{n'-1})`:
if `hyperSub L t_L F = (linearForm i₀ α) ^ a * R_L` (`1 ≤ a ≤ 3`, `L_L ∤ R_L`) and `F` is an
irreducible homogeneous cubic in `n' + 1 ≥ 4` variables, then `False`. -/
private theorem ode_endgame_of_linear_factor {E L : Type*}
    [Field E] [CharZero E] [IsAlgClosed E] [Field L] {n' : ℕ}
    [Algebra E L] [Algebra (FractionRing (MvPolynomial (Fin n') E)) L]
    [IsScalarTower E (FractionRing (MvPolynomial (Fin n') E)) L]
    [Algebra.IsIntegral (FractionRing (MvPolynomial (Fin n') E)) L]
    (hn' : 3 ≤ n')
    (F : MvPolynomial (Fin (n' + 1)) E)
    (hF_hom : F.IsHomogeneous 3) (hF_irred : Irreducible F)
    (D : Fin n' → Derivation E L L)
    (hD_ext : ∀ (k : Fin n') (c : FractionRing (MvPolynomial (Fin n') E)),
      D k (algebraMap (FractionRing (MvPolynomial (Fin n') E)) L c) =
        algebraMap (FractionRing (MvPolynomial (Fin n') E)) L
          (extendFractionRing (MvPolynomial.pderiv (R := E) k) c))
    (i₀ : Fin n') (α : Fin n' → L) (a : ℕ) (R_L : MvPolynomial (Fin n') L)
    (ha_ge : 1 ≤ a) (ha_le : a ≤ 3)
    (hPL_fac : hyperSub L (fun j ↦ algebraMap (FractionRing (MvPolynomial (Fin n') E)) L
      (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E))
        (MvPolynomial.X j))) F = (linearForm i₀ α) ^ a * R_L)
    (hL_ndvd_RL : ¬ linearForm i₀ α ∣ R_L) : False := by
  classical
  let t_L : Fin n' → L := fun j ↦ algebraMap (FractionRing (MvPolynomial (Fin n') E)) L
    (algebraMap (MvPolynomial (Fin n') E) (FractionRing (MvPolynomial (Fin n') E)) (MvPolynomial.X j))
  let L_L : MvPolynomial (Fin n') L := linearForm i₀ α
  let P_L : MvPolynomial (Fin n') L := hyperSub L t_L F
  have hDt : ∀ k j : Fin n', D k (t_L j) = if j = k then 1 else 0 := by
    intro k j
    rw [hD_ext k, extendFractionRing_algebraMap]
    by_cases hjk : j = k
    · subst hjk; simp [MvPolynomial.pderiv_X_self]
    · rw [MvPolynomial.pderiv_X_of_ne hjk, map_zero, map_zero, ite_eq_right (fun h ↦ absurd h hjk)]
  have hPDE : ∀ k m : Fin n',
      MvPolynomial.X m * polyDeriv (D k) P_L = MvPolynomial.X k * polyDeriv (D m) P_L := by
    intro k m
    rw [polyDeriv_hyperSub (D k) t_L k (hDt k) F, polyDeriv_hyperSub (D m) t_L m (hDt m) F]
    ring
  have hL_dvd_cross : ∀ k m : Fin n',
      L_L ∣ MvPolynomial.X m * polyDeriv (D k) L_L - MvPolynomial.X k * polyDeriv (D m) L_L := by
    intro k m
    have hD_fac : ∀ r : Fin n',
        polyDeriv (D r) P_L =
          L_L ^ (a - 1) * (MvPolynomial.C (a : L) * polyDeriv (D r) L_L * R_L +
            L_L * polyDeriv (D r) R_L) := by
      intro r
      rw [show P_L = L_L ^ a * R_L from hPL_fac, (polyDeriv (D r)).leibniz,
        (polyDeriv (D r)).leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
      have ha1 : L_L ^ a = L_L ^ (a - 1) * L_L := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      conv_lhs => rw [ha1]
      have hcast : (a : MvPolynomial (Fin n') L) = MvPolynomial.C (a : L) := by simp
      rw [hcast]
      ring
    have h1 := hPDE k m
    rw [hD_fac k, hD_fac m] at h1
    have h2 : L_L ^ (a - 1) *
        (MvPolynomial.X m * (MvPolynomial.C (a : L) * polyDeriv (D k) L_L * R_L +
            L_L * polyDeriv (D k) R_L) -
          MvPolynomial.X k * (MvPolynomial.C (a : L) * polyDeriv (D m) L_L * R_L +
            L_L * polyDeriv (D m) R_L)) = 0 := by
      linear_combination h1
    have h3 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero (a - 1) (linearForm_ne_zero i₀ α))
    have h4 : MvPolynomial.C (a : L) *
        (MvPolynomial.X m * polyDeriv (D k) L_L - MvPolynomial.X k * polyDeriv (D m) L_L) * R_L =
        L_L * (MvPolynomial.X k * polyDeriv (D m) R_L - MvPolynomial.X m * polyDeriv (D k) R_L) := by
      linear_combination h3
    have hdvd_prod : L_L ∣ MvPolynomial.C (a : L) *
        (MvPolynomial.X m * polyDeriv (D k) L_L - MvPolynomial.X k * polyDeriv (D m) L_L) * R_L :=
      ⟨_, h4⟩
    have hL_dvd_left : L_L ∣ MvPolynomial.C (a : L) *
        (MvPolynomial.X m * polyDeriv (D k) L_L - MvPolynomial.X k * polyDeriv (D m) L_L) :=
      ((linearForm_dvd_mul i₀ α _ R_L).mp hdvd_prod).resolve_right hL_ndvd_RL
    have ha_ne : (a : L) ≠ 0 := by
      have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
      exact Nat.cast_ne_zero.mpr (by omega)
    rcases hL_dvd_left with ⟨Q, hQ⟩
    refine ⟨MvPolynomial.C (a : L)⁻¹ * Q, ?_⟩
    calc MvPolynomial.X m * polyDeriv (D k) L_L - MvPolynomial.X k * polyDeriv (D m) L_L
        = MvPolynomial.C (a : L)⁻¹ * (MvPolynomial.C (a : L) *
            (MvPolynomial.X m * polyDeriv (D k) L_L - MvPolynomial.X k * polyDeriv (D m) L_L)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha_ne, map_one, one_mul]
      _ = MvPolynomial.C (a : L)⁻¹ * (L_L * Q) := by rw [hQ]
      _ = L_L * (MvPolynomial.C (a : L)⁻¹ * Q) := by ring
  have hsubst_DL : ∀ k : Fin n',
      linearSubst i₀ α (polyDeriv (D k) L_L) = polyDeriv (D k) L_L := by
    intro k
    rw [polyDeriv_linearForm, map_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hne : r ≠ i₀ := Finset.ne_of_mem_erase hr
    simp [linearSubst, hne]
  have hcross_eq : ∀ k m : Fin n', k ≠ i₀ → m ≠ i₀ →
      MvPolynomial.X m * polyDeriv (D k) L_L = MvPolynomial.X k * polyDeriv (D m) L_L := by
    intro k m hk hm
    have h0 := (linearForm_dvd_iff i₀ α _).mp (hL_dvd_cross k m)
    rw [map_sub, map_mul, map_mul, hsubst_DL k, hsubst_DL m] at h0
    simp only [linearSubst, MvPolynomial.aeval_X,
      ite_eq_right (fun h ↦ absurd h hm), ite_eq_right (fun h ↦ absurd h hk)] at h0
    exact sub_eq_zero.mp h0
  have hXX : ∀ a b : Fin n',
      (MvPolynomial.X a : MvPolynomial (Fin n') L) * MvPolynomial.X b =
        MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : L) := fun a b ↦ by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  have hcoeff_X_DL : ∀ (k m r : Fin n') (hr : r ≠ i₀),
      (MvPolynomial.X m * polyDeriv (D k) L_L).coeff (Finsupp.single m 1 + Finsupp.single r 1) =
        D k (α r) := by
    intro k m r hr
    rw [polyDeriv_linearForm, Finset.mul_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single r]
    · rw [mul_left_comm, MvPolynomial.coeff_C_mul, hXX, MvPolynomial.coeff_monomial]
      simp
    · intro x _ hxr
      rw [mul_left_comm, MvPolynomial.coeff_C_mul, hXX, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single m 1 + Finsupp.single x 1 ≠
          Finsupp.single m 1 + Finsupp.single r 1 := fun h ↦ by
        have h' := add_left_cancel h
        have := congrArg (fun f : Fin n' →₀ ℕ ↦ f x) h'
        simp [hxr] at this
      rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]
    · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  have hD_off : ∀ k m : Fin n', k ≠ i₀ → m ≠ i₀ → k ≠ m → D k (α m) = 0 := by
    intro k m hk hm hkm
    have h1 := congrArg (fun q : MvPolynomial (Fin n') L ↦
      q.coeff (Finsupp.single m 1 + Finsupp.single m 1)) (hcross_eq k m hk hm)
    rw [hcoeff_X_DL k m m hm] at h1
    rw [h1, polyDeriv_linearForm, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [mul_left_comm, MvPolynomial.coeff_C_mul, hXX, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single k 1 + Finsupp.single x 1 ≠
        Finsupp.single m 1 + Finsupp.single m 1 := fun h ↦ by
      have := congrArg (fun f : Fin n' →₀ ℕ ↦ f k) h
      simp [hkm] at this
    rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]
  have hD_diag : ∀ k m : Fin n', k ≠ i₀ → m ≠ i₀ → D k (α k) = D m (α m) := by
    intro k m hk hm
    by_cases hkm : k = m
    · subst hkm; rfl
    · have h1 := congrArg (fun q : MvPolynomial (Fin n') L ↦
        q.coeff (Finsupp.single m 1 + Finsupp.single k 1)) (hcross_eq k m hk hm)
      rw [hcoeff_X_DL k m k hk, add_comm (Finsupp.single m 1), hcoeff_X_DL m k m hm] at h1
      exact h1
  have hcard_erase : 2 ≤ (Finset.univ.erase i₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
  obtain ⟨k₀, hk₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase i₀).card)
  have hk₀ : k₀ ≠ i₀ := Finset.ne_of_mem_erase hk₀_mem
  let lam : L := - D k₀ (α k₀)
  have hD_k_eq : ∀ k : Fin n', k ≠ i₀ → D k (α k) = -lam := fun k hk ↦ by
    simp only [lam, neg_neg]; exact hD_diag k k₀ hk hk₀
  have hDL_k : ∀ k : Fin n', k ≠ i₀ → polyDeriv (D k) L_L = MvPolynomial.C (-lam) * MvPolynomial.X k := by
    intro k hk
    rw [polyDeriv_linearForm, Finset.sum_eq_single k]
    · rw [hD_k_eq k hk]
    · intro r hr hrk
      rw [hD_off k r hk (Finset.ne_of_mem_erase hr) (Ne.symm hrk), map_zero, zero_mul]
    · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  have hD_i₀ : ∀ r : Fin n', r ≠ i₀ → D i₀ (α r) = lam * α r := by
    have h0 := (linearForm_dvd_iff i₀ α _).mp (hL_dvd_cross k₀ i₀)
    rw [map_sub, map_mul, map_mul, hsubst_DL k₀, hsubst_DL i₀, hDL_k k₀ hk₀] at h0
    simp only [linearSubst, MvPolynomial.aeval_X, ite_true,
      ite_eq_right (fun h ↦ absurd h hk₀)] at h0
    have hmul : MvPolynomial.X k₀ *
        (MvPolynomial.C lam * (∑ r ∈ Finset.univ.erase i₀, MvPolynomial.C (α r) * MvPolynomial.X r) -
          polyDeriv (D i₀) L_L) = 0 := by
      have hneg : (MvPolynomial.C (-lam) : MvPolynomial (Fin n') L) = -MvPolynomial.C lam :=
        map_neg _ _
      rw [hneg] at h0
      linear_combination h0
    have hpoly := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (MvPolynomial.X_ne_zero k₀))
    intro r hr
    have hc := congrArg (fun q : MvPolynomial (Fin n') L ↦ q.coeff (Finsupp.single r 1)) hpoly.symm
    rw [polyDeriv_linearForm, Finset.mul_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single r, Finset.sum_eq_single r] at hc
    · simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_true, mul_one,
        ← mul_assoc, ← MvPolynomial.C_mul] at hc
      exact hc
    · intro x _ hxr
      rw [← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hsing : Finsupp.single x 1 ≠ Finsupp.single r 1 := fun h ↦
        hxr (by have := congrArg (fun f : Fin n' →₀ ℕ ↦ f x) h; simp [hxr] at this)
      rw [ite_eq_right (fun h ↦ absurd h hsing), mul_zero]
    · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
    · intro x _ hxr
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hsing : Finsupp.single x 1 ≠ Finsupp.single r 1 := fun h ↦
        hxr (by have := congrArg (fun f : Fin n' →₀ ℕ ↦ f x) h; simp [hxr] at this)
      rw [ite_eq_right (fun h ↦ absurd h hsing), mul_zero]
    · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  have hD_comm : ∀ (k m : Fin n') (x : L), D k (D m x) = D m (D k x) := fun k m x ↦
    derivation_comm_of_comm_on_ring (MvPolynomial.pderiv k) (MvPolynomial.pderiv m)
      (fun a ↦ MvPolynomial.pderiv_comm k m a) (D k) (D m) (hD_ext k) (hD_ext m) x
  have hD_lam_ne : ∀ m : Fin n', m ≠ i₀ → D m lam = 0 := by
    intro m hm
    have hcard2 : 0 < ((Finset.univ.erase i₀).erase m).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)]; omega
    obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp hcard2
    have hkm : k ≠ m := Finset.ne_of_mem_erase hk_mem
    have hki : k ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk_mem)
    have h1 : D m (-lam) = 0 := by
      rw [← hD_k_eq k hki, hD_comm m k (α k), hD_off m k hm hki (Ne.symm hkm), map_zero]
    rw [map_neg, neg_eq_zero] at h1
    exact h1
  have hD_lam_i₀ : D i₀ lam = lam ^ 2 := by
    have h1 : D i₀ (-lam) = -(lam ^ 2) := by
      rw [← hD_k_eq k₀ hk₀, hD_comm i₀ k₀ (α k₀), hD_i₀ k₀ hk₀, (D k₀).leibniz,
        hD_lam_ne k₀ hk₀, hD_k_eq k₀ hk₀, smul_eq_mul, smul_eq_mul]
      ring
    rw [map_neg] at h1
    exact neg_inj.mp h1
  have hL_dvd_P : L_L ∣ P_L := by
    change L_L ∣ hyperSub L t_L F
    rw [hPL_fac]
    exact dvd_mul_of_dvd_left (dvd_pow_self L_L (by omega)) R_L
  have hcontra_of_linear_dvd : ∀ (j₀ : Fin (n' + 1)) (c : Fin (n' + 1) → E),
      linearForm j₀ c ∣ F → False := by
    intro j₀ c ⟨Q, hQ⟩
    have hL_nu : ¬ IsUnit (linearForm j₀ c) :=
      not_isUnit_of_isHomogeneous_pos (by omega) (linearForm_ne_zero j₀ c)
        (linearForm_isHomogeneous j₀ c)
    have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hF_irred.ne_zero)
    have ⟨_, hQ_hom, hdeg_sum⟩ :=
      isHomogeneous_of_mul_isHomogeneous (hQ ▸ hF_irred.ne_zero) (hQ ▸ hF_hom)
    have hL_deg : (linearForm j₀ c).totalDegree = 1 :=
      (linearForm_isHomogeneous j₀ c).totalDegree (linearForm_ne_zero j₀ c)
    have hQ_nu : ¬ IsUnit Q :=
      not_isUnit_of_isHomogeneous_pos (by omega) hQ_ne hQ_hom
    rcases hF_irred.isUnit_or_isUnit hQ with h1 | h2
    · exact hL_nu h1
    · exact hQ_nu h2
  by_cases hlam : lam = 0
  · have hα_const : ∀ r : Fin n', r ≠ i₀ → ∃ c : E, α r = algebraMap E L c := by
      intro r hr
      refine const_field_eq_base D hD_ext (α r) fun k ↦ ?_
      by_cases hki : k = i₀
      · subst hki; rw [hD_i₀ r hr, hlam, zero_mul]
      · by_cases hkr : k = r
        · subst hkr; rw [hD_k_eq k hki, hlam, neg_zero]
        · exact hD_off k r hki hr hkr
    let c_E : Fin (n' + 1) → E := fun j ↦
      if hj : j.val < n' then
        if hji : (⟨j.val, hj⟩ : Fin n') = i₀ then 0
        else Classical.choose (hα_const ⟨j.val, hj⟩ hji)
      else 0
    have hc_last : c_E (Fin.last n') = 0 := by simp [c_E]
    have hc_spec : ∀ r : Fin n', r ≠ i₀ → α r = algebraMap E L (c_E r.castSucc) := by
      intro r hr
      simp only [c_E, Fin.val_castSucc, r.isLt, dite_true, Fin.eta, dif_neg hr]
      exact Classical.choose_spec (hα_const r hr)
    exact hcontra_of_linear_dvd i₀.castSucc c_E
      (ode_case_zero F i₀ k₀ hk₀ α c_E hc_last hc_spec hL_dvd_P)
  · let u : L := -lam⁻¹
    have hDu : ∀ k : Fin n', D k u = if k = i₀ then 1 else 0 := by
      intro k
      have h1 : D k (lam * u) = 0 := by
        have hlu : lam * u = -1 := by simp only [u, mul_neg, mul_inv_cancel₀ hlam]
        rw [hlu, map_neg, (D k).map_one_eq_zero, neg_zero]
      rw [(D k).leibniz, smul_eq_mul, smul_eq_mul] at h1
      by_cases hki : k = i₀
      · rw [hki] at h1 ⊢
        simp only [ite_true]
        rw [hD_lam_i₀] at h1
        have h2 : lam * (D i₀ u - 1) = 0 := by
          have : lam ^ 2 * u = -lam := by
            simp only [u, sq, mul_assoc, mul_neg, mul_inv_cancel₀ hlam, mul_one]
          linear_combination h1 - this
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hlam)
      · rw [ite_eq_right (fun h ↦ absurd h hki), hD_lam_ne k hki, mul_zero, add_zero] at *
        exact (mul_eq_zero.mp h1).resolve_left hlam
    have hDuα : ∀ (m : Fin n') (hm : m ≠ i₀) (k : Fin n'),
        D k (u * α m) = if k = m then 1 else 0 := by
      intro m hm k
      rw [(D k).leibniz, hDu k, smul_eq_mul, smul_eq_mul]
      by_cases hki : k = i₀
      · rw [hki]
        simp only [ite_true, Ne.symm hm, ite_false, hD_i₀ m hm, mul_one]
        simp only [u, neg_mul, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul, neg_add_cancel]
      · rw [ite_eq_right (fun h ↦ absurd h hki), mul_zero, add_zero]
        by_cases hkm : k = m
        · rw [hkm] at hki ⊢
          simp only [ite_true, hD_k_eq m hki]
          simp only [u, neg_mul_neg, inv_mul_cancel₀ hlam]
        · rw [ite_eq_right (fun h ↦ absurd h hkm), hD_off k m hki hm hkm, mul_zero]
    have hu_const : ∃ c : E, u - t_L i₀ = algebraMap E L c :=
      const_field_eq_base D hD_ext (u - t_L i₀) fun k ↦ by
        rw [map_sub, hDu k, hDt k i₀]
        by_cases hki : k = i₀
        · subst hki; simp
        · simp [hki, Ne.symm hki]
    have huα_const : ∀ m : Fin n', m ≠ i₀ → ∃ c : E, u * α m - t_L m = algebraMap E L c := by
      intro m hm
      exact const_field_eq_base D hD_ext (u * α m - t_L m) fun k ↦ by
        rw [map_sub, hDuα m hm k, hDt k m]
        by_cases hkm : k = m
        · subst hkm; simp
        · simp [hkm, Ne.symm hkm]
    let c_E : Fin (n' + 1) → E := fun j ↦
      if hj : j.val < n' then
        if hji : (⟨j.val, hj⟩ : Fin n') = i₀ then Classical.choose hu_const
        else Classical.choose (huα_const ⟨j.val, hj⟩ hji)
      else 0
    have hu_eq : u = t_L i₀ + algebraMap E L (c_E i₀.castSucc) := by
      have h := Classical.choose_spec hu_const
      simp only [c_E, Fin.val_castSucc, i₀.isLt, dite_true, Fin.eta, dif_pos rfl]
      exact eq_add_of_sub_eq' h
    have huα_eq : ∀ m : Fin n', m ≠ i₀ → u * α m = t_L m + algebraMap E L (c_E m.castSucc) := by
      intro m hm
      have h := Classical.choose_spec (huα_const m hm)
      simp only [c_E, Fin.val_castSucc, m.isLt, dite_true, Fin.eta, dif_neg hm]
      exact eq_add_of_sub_eq' h
    exact hcontra_of_linear_dvd (Fin.last n') c_E
      (ode_case_nonzero F hF_hom i₀ k₀ hk₀ α u c_E hu_eq huα_eq hL_dvd_P)

end ODEEndgame

/-- **Elementary Hyperplane Bertini for Cubics (`m₀ = 3`, `n' ≥ 3`)**: Over an algebraically closed
characteristic-zero field `E`, if `F ∈ E[v_0, ..., v_{n'}]` (`n' ≥ 3`) is an irreducible
homogeneous cubic, then its restriction to a generic hyperplane `v_{n'} = ∑_{i < n'} t_i v_i`
remains irreducible over `AlgebraicClosure (Frac(E[t_0, ..., t_{n'-1}]))`. -/
theorem cubic_hyperplane_bertini_impl {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    {n' : ℕ} (hn' : 3 ≤ n')
    (F : MvPolynomial (Fin (n' + 1)) E)
    (hF_hom : F.IsHomogeneous 3) (hF_irred : Irreducible F) :
    let F_t : MvPolynomial (Fin n' ⊕ Fin n') E :=
      MvPolynomial.aeval (fun i : Fin (n' + 1) =>
        if hi : i.val < n' then MvPolynomial.X (Sum.inr ⟨i.val, hi⟩)
        else ∑ j : Fin n', MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j)) F
    IsAbsIrredOverFrac F_t := by
  intro F_t
  classical
  let R := MvPolynomial (Fin n') E
  let K₀ := FractionRing R
  let Kbar := AlgebraicClosure K₀
  have hK₀_inj : Function.Injective (algebraMap R K₀) := IsFractionRing.injective R K₀
  have hKbar_inj : Function.Injective (algebraMap K₀ Kbar) := (algebraMap K₀ Kbar).injective
  have hRKbar_inj : Function.Injective (algebraMap R Kbar) := by
    have : (algebraMap R Kbar : R → Kbar) = (algebraMap K₀ Kbar) ∘ (algebraMap R K₀) := by
      ext a; exact IsScalarTower.algebraMap_apply R K₀ Kbar a
    rw [this]; exact hKbar_inj.comp hK₀_inj
  let t_bar : Fin n' → Kbar := fun j ↦ algebraMap R Kbar (MvPolynomial.X j)
  let P : MvPolynomial (Fin n') Kbar :=
    MvPolynomial.map (algebraMap K₀ Kbar) (toFieldPoly (algebraMap R K₀) F_t)
  change Irreducible P
  have hP_eq : P = hyperSub Kbar t_bar F := by
    let φ₁ : MvPolynomial (Fin (n' + 1)) E →+* MvPolynomial (Fin n') Kbar :=
      (MvPolynomial.map (algebraMap K₀ Kbar)).comp
        ((toFieldPoly (algebraMap R K₀)).comp
          (MvPolynomial.aeval (fun i : Fin (n' + 1) ↦
            if hi : i.val < n' then MvPolynomial.X (Sum.inr ⟨i.val, hi⟩)
            else ∑ j : Fin n', MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j))).toRingHom)
    have hφ : φ₁ = (hyperSub Kbar t_bar).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [φ₁, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, toFieldPoly, hyperSub]
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          RingHom.comp_apply, MvPolynomial.map_C]
        change MvPolynomial.C (algebraMap K₀ Kbar (algebraMap R K₀ (MvPolynomial.C r))) =
          MvPolynomial.C (algebraMap E Kbar r)
        congr 1
      · intro i
        simp only [φ₁, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, hyperSub]
        split_ifs with hi
        · simp [toFieldPoly]
        · simp [toFieldPoly, t_bar, IsScalarTower.algebraMap_apply R K₀ Kbar]
    exact RingHom.congr_fun hφ F
  have hP_hom : P.IsHomogeneous 3 := hP_eq ▸ hyperSub_isHomogeneous t_bar hF_hom
  have hP_ne : P ≠ 0 := by
    rw [hP_eq]
    have hR_ne := hyperSub_ne_zero (by omega) F hF_irred.ne_zero
    have hmap : hyperSub Kbar t_bar F =
        MvPolynomial.map (algebraMap R Kbar) (hyperSub R MvPolynomial.X F) := by
      let ψ : MvPolynomial (Fin (n' + 1)) E →+* MvPolynomial (Fin n') Kbar :=
        (MvPolynomial.map (algebraMap R Kbar)).comp (hyperSub R MvPolynomial.X).toRingHom
      have hψ : ψ = (hyperSub Kbar t_bar).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            hyperSub, MvPolynomial.aeval_C]
          change MvPolynomial.map (algebraMap R Kbar) (MvPolynomial.C (algebraMap E R r)) =
            MvPolynomial.C (algebraMap E Kbar r)
          rw [MvPolynomial.map_C, ← IsScalarTower.algebraMap_apply E R Kbar]
        · intro i
          simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            hyperSub, MvPolynomial.aeval_X]
          split_ifs with hi
          · simp
          · simp [t_bar]
      exact (RingHom.congr_fun hψ F).symm
    rw [hmap]
    exact fun h0 ↦ hR_ne (MvPolynomial.map_injective (algebraMap R Kbar) hRKbar_inj
      (by rw [h0, map_zero]))
  by_contra hP_red
  obtain ⟨i₀, α_bar, a, R_bar, ha_ge, ha_le, hP_fac, hL_ndvd_R⟩ :=
    exists_linear_factor_of_not_irred_cubic hP_ne hP_hom hP_red
  let S : Finset Kbar :=
    Finset.univ.image α_bar ∪ R_bar.support.image (fun m ↦ R_bar.coeff m)
  obtain ⟨L, hS_mem, hExt_all⟩ := exists_intermediateField_extend_derivs (E := E) (K₀ := K₀) S
  have hD_exists : ∀ k : Fin n', ∃ D : Derivation E L L,
      ∀ c : K₀, D (algebraMap K₀ L c) =
        algebraMap K₀ L (extendFractionRing (MvPolynomial.pderiv (R := E) k) c) :=
    fun k ↦ hExt_all (extendFractionRing (MvPolynomial.pderiv (R := E) k))
  choose D hD_ext using hD_exists
  let α : Fin n' → L := fun m ↦ ⟨α_bar m, hS_mem _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ m)))⟩
  let R_L : MvPolynomial (Fin n') L :=
    ∑ m ∈ R_bar.support.attach, MvPolynomial.monomial m.1
      ⟨R_bar.coeff m.1, hS_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m.2))⟩
  let t_L : Fin n' → L := fun j ↦ algebraMap K₀ L (algebraMap R K₀ (MvPolynomial.X j))
  let L_L : MvPolynomial (Fin n') L := linearForm i₀ α
  let P_L : MvPolynomial (Fin n') L := hyperSub L t_L F
  have hLval_inj : Function.Injective (algebraMap L Kbar) := (algebraMap L Kbar).injective
  have hmap_L : MvPolynomial.map (algebraMap L Kbar) L_L = linearForm i₀ α_bar := by
    simp [L_L, linearForm, α]
  have hmap_R : MvPolynomial.map (algebraMap L Kbar) R_L = R_bar := by
    simp only [R_L, map_sum, MvPolynomial.map_monomial]
    change ∑ m ∈ R_bar.support.attach, MvPolynomial.monomial m.1 (R_bar.coeff m.1) = R_bar
    rw [Finset.sum_attach (f := fun m ↦ MvPolynomial.monomial m (R_bar.coeff m))]
    exact R_bar.as_sum.symm
  have hmap_P : MvPolynomial.map (algebraMap L Kbar) P_L = P := by
    rw [hP_eq]
    let ψ : MvPolynomial (Fin (n' + 1)) E →+* MvPolynomial (Fin n') Kbar :=
      (MvPolynomial.map (algebraMap L Kbar)).comp (hyperSub L t_L).toRingHom
    have hψ : ψ = (hyperSub Kbar t_bar).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          hyperSub, MvPolynomial.aeval_C]
        change MvPolynomial.map (algebraMap L Kbar) (MvPolynomial.C (algebraMap E L r)) =
          MvPolynomial.C (algebraMap E Kbar r)
        rw [MvPolynomial.map_C]
        rfl
      · intro i
        simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          hyperSub, MvPolynomial.aeval_X]
        split_ifs with hi
        · simp
        · simp [t_L, t_bar, IsScalarTower.algebraMap_apply R K₀ Kbar]
    exact RingHom.congr_fun hψ F
  have hPL_fac : P_L = L_L ^ a * R_L := by
    apply MvPolynomial.map_injective (algebraMap L Kbar) hLval_inj
    rw [hmap_P, map_mul, map_pow, hmap_L, hmap_R, hP_fac]
  have hL_ndvd_RL : ¬ L_L ∣ R_L := fun ⟨Q, hQ⟩ ↦ hL_ndvd_R ⟨MvPolynomial.map (algebraMap L Kbar) Q, by
    rw [← hmap_R, hQ, map_mul, hmap_L]⟩
  exact ode_endgame_of_linear_factor hn' F hF_hom hF_irred D hD_ext i₀ α a R_L ha_ge ha_le
    hPL_fac hL_ndvd_RL

end Depth4RankBound
