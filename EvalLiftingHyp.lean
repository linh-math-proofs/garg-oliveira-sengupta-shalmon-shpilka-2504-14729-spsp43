module

public import Defs
public import Common
public import Regularization
public import StrongQuotients
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Nullstellensatz

/-!
# EvalLiftingHyp: Lemma 2.4(ii) (`eval_lifting_hypersurface`)

Formalizes Lemma 2.4(ii) of the paper (evaluation lifting on an irreducible hypersurface `Z(H)`).

## Structure
1. Matrix rank Zariski-openness on an irreducible hypersurface `Z(H)`.
2. Finite-dimensional degree-`j` ideal and subspace rank matrices affine-linear in `γ`.
3. Stars-and-bars bound and separating points on a Zariski-open `Ω₀ ⊆ Z(H)`.
4. Weighted-homogeneous divisibility and injectivity of multi-evaluation on `P_sub`.
5. Assembly of `eval_lifting_hypersurface_impl` via pigeonhole and minor nonvanishing.
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. Matrix Rank Zariski-Openness on `Z(H)` -/

private lemma finrank_span_range_col_eq_rank {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    Module.finrank K (Submodule.span K (Set.range A.col)) = A.rank := by
  rw [← Matrix.range_mulVecLin, Matrix.rank]

/-- Over a field, a matrix of rank `k` has a `k × k` submatrix with nonzero determinant. -/
private lemma exists_submatrix_det_ne_zero_of_rank {K : Type*} [Field K] {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) K) :
    ∃ (row : Fin A.rank → Fin r) (col : Fin A.rank → Fin c),
      (A.submatrix row col).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan_row, hli_row⟩ := exists_linearIndependent' K A.row
  have : Finite κ := Finite.of_injective a ha
  let _instκ : Fintype κ := Fintype.ofFinite κ
  have hcard_row : A.rank = Fintype.card κ := by
    rw [← Matrix.rank_transpose, ← finrank_span_range_col_eq_rank]
    have htr : Set.range A.transpose.col = Set.range A.row := rfl
    rw [htr, ← hspan_row, finrank_span_eq_card hli_row]
  let e_row : Fin A.rank ≃ κ := (finCongr hcard_row).trans (Fintype.equivFin κ).symm
  let row : Fin A.rank → Fin r := a ∘ e_row
  have hli_r : LinearIndependent K (A.submatrix row id).row := by
    have hfun : (A.submatrix row id).row = (A.row ∘ a) ∘ e_row := rfl
    rw [hfun]
    exact hli_row.comp e_row e_row.injective
  let B : Matrix (Fin A.rank) (Fin c) K := A.submatrix row id
  have hB_rank : B.rank = A.rank := by
    rw [← Matrix.rank_transpose, ← finrank_span_range_col_eq_rank]
    have htr : Set.range B.transpose.col = Set.range B.row := rfl
    rw [htr, finrank_span_eq_card hli_r, Fintype.card_fin]
  obtain ⟨κ', b, hb, hspan_col, hli_col⟩ := exists_linearIndependent' K B.col
  have : Finite κ' := Finite.of_injective b hb
  let _instκ' : Fintype κ' := Fintype.ofFinite κ'
  have hcard_col : A.rank = Fintype.card κ' := by
    rw [← hB_rank, ← finrank_span_range_col_eq_rank, ← hspan_col, finrank_span_eq_card hli_col]
  let e_col : Fin A.rank ≃ κ' := (finCongr hcard_col).trans (Fintype.equivFin κ').symm
  let col : Fin A.rank → Fin c := b ∘ e_col
  have hli_c : LinearIndependent K (B.submatrix id col).col := by
    have hfun : (B.submatrix id col).col = (B.col ∘ b) ∘ e_col := rfl
    rw [hfun]
    exact hli_col.comp e_col e_col.injective
  have hdet : (B.submatrix id col).det ≠ 0 := by
    have hunit : IsUnit (B.submatrix id col) :=
      Matrix.linearIndependent_col_iff_isUnit.mp hli_c
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  refine ⟨row, col, ?_⟩
  simpa [B, Matrix.submatrix_submatrix] using hdet

/-- Nonvanishing of a single maximal minor at `γ₀ ∈ Z(H)` preserves `rank ≥ rank(γ₀)` on a
nonempty Zariski-open subset of `Z(H)`. -/
private lemma forGeneralOn_matrix_rank_ge_of_point {K : Type} [Field K] {n r c : ℕ}
    {H : MvPolynomial (Fin n) K} (M : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) K))
    (γ₀ : Fin n → K) (hγ₀ : MvPolynomial.eval γ₀ H = 0) :
    ForGeneralOn K H fun γ =>
      (M.map (MvPolynomial.eval γ₀)).rank ≤ (M.map (MvPolynomial.eval γ)).rank := by
  classical
  obtain ⟨row, col, hdet₀⟩ := exists_submatrix_det_ne_zero_of_rank (M.map (MvPolynomial.eval γ₀))
  let g : MvPolynomial (Fin n) K := (M.submatrix row col).det
  have hmap_det : ∀ γ : Fin n → K,
      MvPolynomial.eval γ g = ((M.map (MvPolynomial.eval γ)).submatrix row col).det := by
    intro γ
    change (MvPolynomial.eval γ) (M.submatrix row col).det = _
    rw [RingHom.map_det]
    congr 1
  have hg₀ : MvPolynomial.eval γ₀ g ≠ 0 := by
    rw [hmap_det]
    exact hdet₀
  refine ⟨g, ?_, fun γ _ hγg => ?_⟩
  · intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    have := congrArg (MvPolynomial.eval γ₀) hq
    rw [map_mul, hγ₀, zero_mul] at this
    exact hg₀ this
  · rw [hmap_det] at hγg
    have h1 := Matrix.rank_of_det_ne_zero hγg
    have h2 := Matrix.rank_submatrix_le (M.map (MvPolynomial.eval γ)) row col
    rw [h1, Fintype.card_fin] at h2
    exact h2

/-- On an irreducible hypersurface `Z(H)` over an algebraically closed field, a polynomial matrix
achieves a constant maximum rank `r₀` on a nonempty Zariski-open subset of `Z(H)`. -/
private lemma exists_forGeneralOn_matrix_rank_eq {K : Type} [Field K] [IsAlgClosed K] {n r c : ℕ}
    {H : MvPolynomial (Fin n) K} (hH : Irreducible H)
    (M : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) K)) :
    ∃ r₀ : ℕ,
      (∀ γ : Fin n → K, MvPolynomial.eval γ H = 0 → (M.map (MvPolynomial.eval γ)).rank ≤ r₀) ∧
      ForGeneralOn K H (fun γ => (M.map (MvPolynomial.eval γ)).rank = r₀) := by
  classical
  have hne : ∃ γ : Fin n → K, MvPolynomial.eval γ H = 0 := by
    have htriv : ForGeneralOn K H (fun _ => True) := by
      refine ⟨1, ?_, fun _ _ _ => trivial⟩
      intro h1
      rw [Ideal.mem_span_singleton] at h1
      exact hH.not_isUnit (isUnit_of_dvd_one h1)
    rcases forGeneralOn_exists hH htriv with ⟨γ, hγ, _⟩
    exact ⟨γ, hγ⟩
  let S : Finset ℕ := (Finset.range (r + 1)).filter
    (fun k => ∃ γ : Fin n → K, MvPolynomial.eval γ H = 0 ∧ (M.map (MvPolynomial.eval γ)).rank = k)
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨γ, hγ⟩
    refine ⟨(M.map (MvPolynomial.eval γ)).rank, Finset.mem_filter.mpr ⟨?_, γ, hγ, rfl⟩⟩
    rw [Finset.mem_range]
    have hle : (M.map (MvPolynomial.eval γ)).rank ≤ r := by
      simpa using Matrix.rank_le_card_height (M.map (MvPolynomial.eval γ))
    omega
  obtain ⟨r₀, hr₀_eq⟩ : ∃ r₀, r₀ = S.max' hS_ne := ⟨S.max' hS_ne, rfl⟩
  have hr₀_mem : r₀ ∈ S := hr₀_eq ▸ Finset.max'_mem S hS_ne
  rcases (Finset.mem_filter.mp hr₀_mem).2 with ⟨γ₀, hγ₀, hrank₀⟩
  have hmax : ∀ γ : Fin n → K, MvPolynomial.eval γ H = 0 →
      (M.map (MvPolynomial.eval γ)).rank ≤ r₀ := by
    intro γ hγ
    rw [hr₀_eq]
    refine Finset.le_max' S _ (Finset.mem_filter.mpr ⟨?_, γ, hγ, rfl⟩)
    rw [Finset.mem_range]
    have hle : (M.map (MvPolynomial.eval γ)).rank ≤ r := by
      simpa using Matrix.rank_le_card_height (M.map (MvPolynomial.eval γ))
    omega
  rcases forGeneralOn_matrix_rank_ge_of_point M γ₀ hγ₀ with ⟨g, hg, hge⟩
  refine ⟨r₀, hmax, g, hg, fun γ hγH hγg => ?_⟩
  have h1 := hge γ hγH hγg
  rw [hrank₀] at h1
  exact le_antisymm (hmax γ hγH) h1

/-! ## 2. Degree-`j` Ideal and Subspace Rank Matrices -/

private lemma finiteDimensional_homogeneousSubmodule_aux (K : Type) [Field K] (N d : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K d) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin N) K d)

private lemma homogeneousComponent_eq_zero_of_ne {K : Type} [Field K] {N d k : ℕ}
    {p : MvPolynomial (Fin N) K} (hp : p.IsHomogeneous d) (hdk : d ≠ k) :
    MvPolynomial.homogeneousComponent k p = 0 := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hm
  · by_contra hne
    have h1 := hp hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    rw [Finsupp.degree_eq_sum] at hm
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
    exact hdk (h1.symm.trans hm)
  · rfl

private lemma quotHomogComp_of_isQuotForm_aux {K : Type} [Field K] {N e d k : ℕ}
    (U : GradedSubspace K N e) {x : U.quotRing} (hx : IsQuotForm U d x) :
    quotHomogComp U k x = if d = k then x else 0 := by
  rcases hx with ⟨p, hp, rfl⟩
  rw [quotHomogComp_quotMap]
  by_cases hdk : d = k
  · subst hdk
    simp [MvPolynomial.homogeneousComponent_of_mem hp]
  · simp [hdk, homogeneousComponent_eq_zero_of_ne hp hdk]

private lemma isQuotForm_gradedQuotMap {K : Type} [Field K] {N e n j : ℕ}
    (U : GradedSubspace K N e) {V : QuotGradedSubspace U} (b : BasisLift V n)
    (γ : Fin n → K) {r : U.quotRing} (hr : IsQuotForm U j r) :
    IsQuotForm (gradedQuotSpace U b γ) j (gradedQuotMap U b γ r) := by
  rcases hr with ⟨p, hp, rfl⟩
  exact ⟨MvPolynomial.rename Fin.castSucc p,
    MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.castSucc) hp, rfl⟩

/-- `homogeneousComponent j (a * g)` when `g` is homogeneous of degree `dg`. -/
private lemma homogeneousComponent_mul_of_isHomogeneous {K : Type} [Field K] {N dg j : ℕ}
    (a : MvPolynomial (Fin N) K) {g : MvPolynomial (Fin N) K} (hg : g.IsHomogeneous dg) :
    MvPolynomial.homogeneousComponent j (a * g) =
      if dg ≤ j then MvPolynomial.homogeneousComponent (j - dg) a * g else 0 := by
  have ha : a = ∑ t ∈ Finset.range (a.totalDegree + 1), MvPolynomial.homogeneousComponent t a :=
    (MvPolynomial.sum_homogeneousComponent a).symm
  conv_lhs => rw [ha, Finset.sum_mul, map_sum]
  by_cases hle : dg ≤ j
  · simp only [hle, ↓reduceIte]
    have hterm : ∀ t : ℕ,
        MvPolynomial.homogeneousComponent j (MvPolynomial.homogeneousComponent t a * g) =
          if t = j - dg then MvPolynomial.homogeneousComponent t a * g else 0 := by
      intro t
      have hhom : (MvPolynomial.homogeneousComponent t a * g).IsHomogeneous (t + dg) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous t a).mul hg
      by_cases ht : t = j - dg
      · have hsum : t + dg = j := by omega
        simp only [ht, ↓reduceIte]
        have hcomp := MvPolynomial.homogeneousComponent_of_mem (m := j) (hsum ▸ hhom)
        simpa [ht] using hcomp
      · have hne : t + dg ≠ j := by omega
        simp only [ht, ↓reduceIte]
        exact homogeneousComponent_eq_zero_of_ne hhom hne
    simp_rw [hterm]
    by_cases hmem : j - dg ∈ Finset.range (a.totalDegree + 1)
    · rw [Finset.sum_ite_eq' _ _ _]
      simp [hmem]
    · rw [Finset.sum_ite_eq' _ _ _]
      simp only [hmem, ↓reduceIte]
      rw [Finset.mem_range, not_lt] at hmem
      rw [MvPolynomial.homogeneousComponent_eq_zero (j - dg) a (Nat.lt_of_succ_le hmem), zero_mul]
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hhom : (MvPolynomial.homogeneousComponent t a * g).IsHomogeneous (t + dg) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous t a).mul hg
    exact homogeneousComponent_eq_zero_of_ne hhom (by omega)

/-- The degree-`j` slice of `(gradedQuotSpace U b γ).ideal` inside
`MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K j`. -/
private noncomputable def gradedQuotIdealSlice {K : Type} [Field K] {N e n : ℕ}
    (U : GradedSubspace K N e) {V : QuotGradedSubspace U} (b : BasisLift V n)
    (γ : Fin n → K) (j : ℕ) :
    Submodule K (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K j) :=
  Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K j).subtype
    ((gradedQuotSpace U b γ).ideal.restrictScalars K)

/-- For fixed `j`, the degree-`j` slice `gradedQuotIdealSlice U b γ j` is spanned by a fixed
finite number of vectors whose coordinates in a basis of `H_j` are polynomials in `γ`. -/
private lemma exists_poly_matrix_for_idealSlice {K : Type} [Field K] {N e n : ℕ}
    (U : GradedSubspace K N e) {V : QuotGradedSubspace U} (b : BasisLift V n) (j : ℕ) :
    let H_j := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K j
    letI : FiniteDimensional K H_j := finiteDimensional_homogeneousSubmodule_aux K (N + 1) j
    let d_j := Module.finrank K H_j
    ∃ (e_j : H_j ≃ₗ[K] (Fin d_j → K)) (M_j : ℕ)
      (A_j : Matrix (Fin d_j) (Fin M_j) (MvPolynomial (Fin n) K)),
      ∀ γ : Fin n → K,
        (gradedQuotIdealSlice U b γ j).map e_j.toLinearMap =
          Submodule.span K (Set.range (A_j.map (MvPolynomial.eval γ)).col) := by
  classical
  let H_j := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K j
  have : FiniteDimensional K H_j := finiteDimensional_homogeneousSubmodule_aux K (N + 1) j
  let d_j := Module.finrank K H_j
  let e_j : H_j ≃ₗ[K] (Fin d_j → K) := (Module.finBasis K H_j).equivFun
  have hU_fd : ∀ i : Fin e, FiniteDimensional K (U.piece i) := fun i =>
    have := finiteDimensional_homogeneousSubmodule_aux K N (i.val + 1)
    Module.Finite.of_injective
      (Submodule.inclusion (show U.piece i ≤ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1)
        from fun p hp => U.isHomogeneous i p hp))
      (Submodule.inclusion_injective _)
  let degIdx := { i : Fin e // i.val + 1 ≤ j }
  let uBasis (i : Fin e) :=
    have := hU_fd i
    Module.finBasis K (U.piece i)
  let qBasis (k : ℕ) :=
    have := finiteDimensional_homogeneousSubmodule_aux K (N + 1) k
    Module.finBasis K (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K k)
  let IdxL := Σ i : degIdx,
    Fin (Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (j - (i.1.val + 1)))) ×
    Fin (Module.finrank K (U.piece i.1))
  let IdxR := Σ k : { k : Fin n // (b.deg k).val + 1 ≤ j },
    Fin (Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (j - ((b.deg k.1).val + 1))))
  let Idx := IdxL ⊕ IdxR
  let M_j := Fintype.card Idx
  let eqvIdx : Fin M_j ≃ Idx := (Fintype.equivFin Idx).symm
  let genL (x : IdxL) : H_j :=
    ⟨(qBasis (j - (x.1.1.val + 1)) x.2.1).1 *
      MvPolynomial.rename Fin.castSucc (uBasis x.1.1 x.2.2).1, by
      have h1 : ((qBasis (j - (x.1.1.val + 1)) x.2.1).1).IsHomogeneous (j - (x.1.1.val + 1)) :=
        (qBasis (j - (x.1.1.val + 1)) x.2.1).2
      have h2 : (MvPolynomial.rename Fin.castSucc (uBasis x.1.1 x.2.2).1).IsHomogeneous (x.1.1.val + 1) :=
        MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.castSucc)
          (U.isHomogeneous x.1.1 _ (uBasis x.1.1 x.2.2).2)
      have hsum : (j - (x.1.1.val + 1)) + (x.1.1.val + 1) = j := Nat.sub_add_cancel x.1.2
      have hm := h1.mul h2
      rw [hsum] at hm
      exact hm⟩
  let genR_const (x : IdxR) : H_j :=
    ⟨(qBasis (j - ((b.deg x.1.1).val + 1)) x.2).1 *
      MvPolynomial.rename Fin.castSucc (b.poly x.1.1), by
      have h1 : ((qBasis (j - ((b.deg x.1.1).val + 1)) x.2).1).IsHomogeneous
          (j - ((b.deg x.1.1).val + 1)) := (qBasis (j - ((b.deg x.1.1).val + 1)) x.2).2
      have h2 : (MvPolynomial.rename Fin.castSucc (b.poly x.1.1)).IsHomogeneous
          ((b.deg x.1.1).val + 1) :=
        MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.castSucc) (b.isHomogeneous x.1.1)
      have hsum : (j - ((b.deg x.1.1).val + 1)) + ((b.deg x.1.1).val + 1) = j :=
        Nat.sub_add_cancel x.1.2
      have hm := h1.mul h2
      rw [hsum] at hm
      exact hm⟩
  let genR_z (x : IdxR) : H_j :=
    ⟨(qBasis (j - ((b.deg x.1.1).val + 1)) x.2).1 *
      (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ^ ((b.deg x.1.1).val + 1), by
      have h1 : ((qBasis (j - ((b.deg x.1.1).val + 1)) x.2).1).IsHomogeneous
          (j - ((b.deg x.1.1).val + 1)) := (qBasis (j - ((b.deg x.1.1).val + 1)) x.2).2
      have h2 : ((MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ^
          ((b.deg x.1.1).val + 1)).IsHomogeneous ((b.deg x.1.1).val + 1) := by
        simpa using (MvPolynomial.isHomogeneous_X K (Fin.last N)).pow ((b.deg x.1.1).val + 1)
      have hsum : (j - ((b.deg x.1.1).val + 1)) + ((b.deg x.1.1).val + 1) = j :=
        Nat.sub_add_cancel x.1.2
      have hm := h1.mul h2
      rw [hsum] at hm
      exact hm⟩
  let gen (γ : Fin n → K) : Idx → H_j
    | Sum.inl x => genL x
    | Sum.inr x => genR_const x - γ x.1.1 • genR_z x
  let A_j : Matrix (Fin d_j) (Fin M_j) (MvPolynomial (Fin n) K) :=
    Matrix.of fun r c =>
      match eqvIdx c with
      | Sum.inl x => MvPolynomial.C (e_j (genL x) r)
      | Sum.inr x => MvPolynomial.C (e_j (genR_const x) r) -
          MvPolynomial.X x.1.1 * MvPolynomial.C (e_j (genR_z x) r)
  refine ⟨e_j, M_j, A_j, fun γ => ?_⟩
  have hcol : ∀ c : Fin M_j, (A_j.map (MvPolynomial.eval γ)).col c = e_j (gen γ (eqvIdx c)) := by
    intro c
    ext r
    simp only [Matrix.col_apply, Matrix.map_apply, A_j, Matrix.of_apply]
    cases h : eqvIdx c with
    | inl x => simp [gen]
    | inr x =>
      simp [gen, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hrange : Set.range (A_j.map (MvPolynomial.eval γ)).col =
      e_j.toLinearMap '' Set.range (gen γ) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨gen γ (eqvIdx c), ⟨eqvIdx c, rfl⟩, (hcol c).symm⟩
    · rintro ⟨_, ⟨idx, rfl⟩, rfl⟩
      refine ⟨eqvIdx.symm idx, ?_⟩
      rw [hcol, Equiv.apply_symm_apply]
  rw [hrange, ← Submodule.map_span]
  congr 1
  have hprod_mem : ∀ (i : Fin e) (hij : i.val + 1 ≤ j)
      (q : MvPolynomial (Fin (N + 1)) K) (hq : q.IsHomogeneous (j - (i.val + 1)))
      (g' : MvPolynomial (Fin (N + 1)) K) (hg' : g' ∈ (gradedQuotSpace U b γ).piece i),
      (⟨q * g', by
        have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
        change (q * g').IsHomogeneous j
        rw [← hsum]
        exact hq.mul ((gradedQuotSpace U b γ).isHomogeneous i g' hg')⟩ : H_j) ∈
      Submodule.span K (Set.range (gen γ)) := by
    intro i hij q hq g' hg'
    have hq_val : q = ∑ t, (qBasis (j - (i.val + 1))).repr ⟨q, hq⟩ t •
        (qBasis (j - (i.val + 1)) t).1 := by
      have h := congrArg Subtype.val ((qBasis (j - (i.val + 1))).sum_repr ⟨q, hq⟩).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
    rw [gradedQuotSpace] at hg'
    dsimp only at hg'
    rw [Submodule.mem_sup] at hg'
    rcases hg' with ⟨u', hu', b', hb', rfl⟩
    have hleft : (⟨q * u', by
        have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
        have hu'_hom : u'.IsHomogeneous (i.val + 1) := by
          rcases hu' with ⟨u0, hu0, rfl⟩
          exact MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.castSucc)
            (U.isHomogeneous i u0 hu0)
        change (q * u').IsHomogeneous j
        rw [← hsum]
        exact hq.mul hu'_hom⟩ : H_j) ∈ Submodule.span K (Set.range (gen γ)) := by
      rcases hu' with ⟨u0, hu0, rfl⟩
      have hu0_val : u0 = ∑ s, (uBasis i).repr ⟨u0, hu0⟩ s • (uBasis i s).1 := by
        have h := congrArg Subtype.val ((uBasis i).sum_repr ⟨u0, hu0⟩).symm
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
      have hval_eq : (⟨q * (MvPolynomial.rename Fin.castSucc).toLinearMap u0, by
            have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
            have hm := hq.mul (MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.castSucc)
              (U.isHomogeneous i u0 hu0))
            rw [hsum] at hm
            exact hm⟩ : H_j) =
          ∑ t, ∑ s, ((qBasis (j - (i.val + 1))).repr ⟨q, hq⟩ t * (uBasis i).repr ⟨u0, hu0⟩ s) •
            gen γ (Sum.inl ⟨⟨i, hij⟩, (t, s)⟩) := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, gen, genL, AlgHom.toLinearMap_apply]
        conv_lhs => rw [hq_val, hu0_val]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hval_eq]
      refine Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun s _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl ⟨⟨i, hij⟩, (t, s)⟩, rfl⟩)
    have hright : (⟨q * b', by
        have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
        have hb'_hom : b'.IsHomogeneous (i.val + 1) :=
          (gradedQuotSpace U b γ).isHomogeneous i b' (Submodule.mem_sup_right hb')
        change (q * b').IsHomogeneous j
        rw [← hsum]
        exact hq.mul hb'_hom⟩ : H_j) ∈ Submodule.span K (Set.range (gen γ)) := by
      refine Submodule.span_induction (p := fun y hy =>
        (⟨q * y, by
          have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
          have hy_hom : y.IsHomogeneous (i.val + 1) :=
            (gradedQuotSpace U b γ).isHomogeneous i y (Submodule.mem_sup_right hy)
          change (q * y).IsHomogeneous j
          rw [← hsum]
          exact hq.mul hy_hom⟩ : H_j) ∈ Submodule.span K (Set.range (gen γ)))
        ?_ ?_ ?_ ?_ hb'
      · rintro _ ⟨k, hk, rfl⟩
        have hk_le : (b.deg k).val + 1 ≤ j := hk ▸ hij
        have hy_hom_k : (MvPolynomial.rename Fin.castSucc (b.poly k) -
            MvPolynomial.C (γ k) * MvPolynomial.X (Fin.last N) ^ (i.val + 1)).IsHomogeneous (i.val + 1) :=
          (gradedQuotSpace U b γ).isHomogeneous i _
            (Submodule.mem_sup_right (Submodule.subset_span ⟨k, hk, rfl⟩))
        have hqy_hom : (q * (MvPolynomial.rename Fin.castSucc (b.poly k) -
            MvPolynomial.C (γ k) * MvPolynomial.X (Fin.last N) ^ (i.val + 1))).IsHomogeneous j := by
          have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
          have hm := hq.mul hy_hom_k
          rw [hsum] at hm
          exact hm
        have hval_eq : (⟨q * (MvPolynomial.rename Fin.castSucc (b.poly k) -
              MvPolynomial.C (γ k) * MvPolynomial.X (Fin.last N) ^ (i.val + 1)), hqy_hom⟩ : H_j) =
            ∑ t, (qBasis (j - ((b.deg k).val + 1))).repr ⟨q, hk ▸ hq⟩ t •
              gen γ (Sum.inr ⟨⟨k, hk_le⟩, t⟩) := by
          apply Subtype.ext
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, gen, genR_const, genR_z,
            Submodule.coe_sub]
          have hq_val' : q = ∑ t, (qBasis (j - ((b.deg k).val + 1))).repr ⟨q, hk ▸ hq⟩ t •
              (qBasis (j - ((b.deg k).val + 1)) t).1 := by
            have h := congrArg Subtype.val ((qBasis (j - ((b.deg k).val + 1))).sum_repr ⟨q, hk ▸ hq⟩).symm
            simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
          conv_lhs => rw [hq_val']
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hpow : (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ^ (i.val + 1) =
              (MvPolynomial.X (Fin.last N)) ^ ((b.deg k).val + 1) := by rw [hk]
          rw [hpow, smul_mul_assoc, mul_sub]
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
          ring
        rw [hval_eq]
        refine Submodule.sum_mem _ fun t _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr ⟨⟨k, hk_le⟩, t⟩, rfl⟩)
      · convert zero_mem (Submodule.span K (Set.range (gen γ)))
        simp
      · intro x y hx_mem hy_mem hx hy
        have hx_hom : (q * x).IsHomogeneous j := by
          have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
          have hm := hq.mul ((gradedQuotSpace U b γ).isHomogeneous i x (Submodule.mem_sup_right hx_mem))
          rw [hsum] at hm; exact hm
        have hy_hom : (q * y).IsHomogeneous j := by
          have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
          have hm := hq.mul ((gradedQuotSpace U b γ).isHomogeneous i y (Submodule.mem_sup_right hy_mem))
          rw [hsum] at hm; exact hm
        have hadd : (⟨q * (x + y), by rw [mul_add]; exact hx_hom.add hy_hom⟩ : H_j) =
            ⟨q * x, hx_hom⟩ + ⟨q * y, hy_hom⟩ := by
          apply Subtype.ext; simp [mul_add]
        rw [hadd]; exact add_mem hx hy
      · intro c x hx_mem hx
        have hx_hom : (q * x).IsHomogeneous j := by
          have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
          have hm := hq.mul ((gradedQuotSpace U b γ).isHomogeneous i x (Submodule.mem_sup_right hx_mem))
          rw [hsum] at hm; exact hm
        have hsmul : (⟨q * (c • x), by
            rw [mul_smul_comm]
            exact Submodule.smul_mem (MvPolynomial.homogeneousSubmodule _ _ _) c hx_hom⟩ : H_j) =
            c • ⟨q * x, hx_hom⟩ := by
          apply Subtype.ext; simp
        rw [hsmul]; exact Submodule.smul_mem _ _ hx
    have hu_hom : (q * u').IsHomogeneous j := by
      have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
      have hu'_hom : u'.IsHomogeneous (i.val + 1) := by
        rcases hu' with ⟨u0, hu0, rfl⟩
        exact MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.castSucc)
          (U.isHomogeneous i u0 hu0)
      have hm := hq.mul hu'_hom
      rw [hsum] at hm; exact hm
    have hb_hom : (q * b').IsHomogeneous j := by
      have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
      have hm := hq.mul ((gradedQuotSpace U b γ).isHomogeneous i b' (Submodule.mem_sup_right hb'))
      rw [hsum] at hm; exact hm
    have hsum_eq : (⟨q * (u' + b'), by rw [mul_add]; exact hu_hom.add hb_hom⟩ : H_j) =
        ⟨q * u', hu_hom⟩ + ⟨q * b', hb_hom⟩ := by
      apply Subtype.ext; simp [mul_add]
    rw [hsum_eq]
    exact add_mem hleft hright
  apply le_antisymm
  · intro ⟨p, hp_hom⟩ hp_mem
    change p ∈ (gradedQuotSpace U b γ).ideal at hp_mem
    have hspan_ideal : (gradedQuotSpace U b γ).ideal =
        Ideal.span (⋃ i : Fin e, ((gradedQuotSpace U b γ).piece i : Set (MvPolynomial (Fin (N + 1)) K))) := by
      rw [GradedSubspace.ideal, GradedSubspace.toSubmodule]
      apply le_antisymm
      · rw [Ideal.span_le]
        intro x hx
        refine Submodule.iSup_induction (motive := fun y => y ∈ Ideal.span _)
          (p := (gradedQuotSpace U b γ).piece) hx ?_ (zero_mem _) (fun _ _ => add_mem)
        intro i y hy
        exact Ideal.subset_span (Set.mem_iUnion.mpr ⟨i, hy⟩)
      · rw [Ideal.span_le]
        intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact Ideal.subset_span (Submodule.mem_iSup_of_mem i hi)
    rw [hspan_ideal, Ideal.span, Finsupp.mem_span_iff_linearCombination] at hp_mem
    rcases hp_mem with ⟨c, hc⟩
    have hself : (⟨p, hp_hom⟩ : H_j) =
        ∑ g ∈ c.support, (⟨MvPolynomial.homogeneousComponent j (c g * g.1),
          MvPolynomial.homogeneousComponent_isHomogeneous j _⟩ : H_j) := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ← map_sum]
      have hp_eq : p = ∑ g ∈ c.support, c g * g.1 := by
        rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum]
        rfl
      rw [← hp_eq]
      have hcomp := MvPolynomial.homogeneousComponent_of_mem (m := j) hp_hom
      simpa using hcomp.symm
    rw [hself]
    refine Submodule.sum_mem _ fun g _ => ?_
    rcases Set.mem_iUnion.mp g.2 with ⟨i, hgi⟩
    have hmul := homogeneousComponent_mul_of_isHomogeneous (j := j) (c g)
      ((gradedQuotSpace U b γ).isHomogeneous i g.1 hgi)
    by_cases hij : i.val + 1 ≤ j
    · simp only [hij, ↓reduceIte] at hmul
      have heq : (⟨MvPolynomial.homogeneousComponent j (c g * g.1),
          MvPolynomial.homogeneousComponent_isHomogeneous j _⟩ : H_j) =
          ⟨MvPolynomial.homogeneousComponent (j - (i.val + 1)) (c g) * g.1, by
            have hsum : (j - (i.val + 1)) + (i.val + 1) = j := Nat.sub_add_cancel hij
            have hm := (MvPolynomial.homogeneousComponent_isHomogeneous (j - (i.val + 1)) (c g)).mul
              ((gradedQuotSpace U b γ).isHomogeneous i g.1 hgi)
            rw [hsum] at hm
            exact hm⟩ := Subtype.ext hmul
      rw [heq]
      exact hprod_mem i hij _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _) g.1 hgi
    · simp only [hij, ↓reduceIte] at hmul
      convert zero_mem (Submodule.span K (Set.range (gen γ)))
      apply Subtype.ext
      exact hmul
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨idx, rfl⟩
    cases idx with
    | inl x =>
      change (genL x).1 ∈ (gradedQuotSpace U b γ).ideal
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      exact Submodule.mem_iSup_of_mem x.1.1 (Submodule.mem_sup_left ⟨_, (uBasis x.1.1 x.2.2).2, rfl⟩)
    | inr x =>
      change (genR_const x - γ x.1.1 • genR_z x).1 ∈ (gradedQuotSpace U b γ).ideal
      have hval : (genR_const x - γ x.1.1 • genR_z x).1 =
          (qBasis (j - ((b.deg x.1.1).val + 1)) x.2).1 *
            (MvPolynomial.rename Fin.castSucc (b.poly x.1.1) -
              MvPolynomial.C (γ x.1.1) * MvPolynomial.X (Fin.last N) ^ ((b.deg x.1.1).val + 1)) := by
        simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, genR_const, genR_z,
          Algebra.smul_def, MvPolynomial.algebraMap_eq]
        ring
      rw [hval]
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      exact Submodule.mem_iSup_of_mem (b.deg x.1.1)
        (Submodule.mem_sup_right (Submodule.subset_span ⟨x.1.1, rfl, rfl⟩))

/-- Abstract rank-nullity identity: `finrank (Q.map f) + finrank (ker f) = finrank (ker f ⊔ Q)`. -/
private lemma finrank_map_add_ker_eq_sup {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [FiniteDimensional K E] (f : E →ₗ[K] F) (Q : Submodule K E) :
    Module.finrank K (Q.map f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K ↥(LinearMap.ker f ⊔ Q) := by
  let g : ↥(LinearMap.ker f ⊔ Q) →ₗ[K] F := f.comp (LinearMap.ker f ⊔ Q).subtype
  have hrange : LinearMap.range g = Q.map f := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨xI, hxI, xQ, hxQ, rfl⟩
      refine ⟨xQ, hxQ, ?_⟩
      change f xQ = f (xI + xQ)
      rw [map_add, LinearMap.mem_ker.mp hxI, zero_add]
    · rintro _ ⟨xQ, hxQ, rfl⟩
      exact ⟨⟨xQ, Submodule.mem_sup_right hxQ⟩, rfl⟩
  have hker : Module.finrank K (LinearMap.ker g) = Module.finrank K (LinearMap.ker f) := by
    let e_ker : LinearMap.ker g ≃ₗ[K] LinearMap.ker f :=
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, Submodule.mem_sup_left hx⟩, hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e_ker.finrank_eq
  have : FiniteDimensional K ↥(LinearMap.ker f ⊔ Q) := inferInstance
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, hker] at hrn
  exact hrn

/-- Rank-nullity matrix formula for the degree-`j` image `P_j.map (gradedQuotMap U b γ)`. -/
private lemma exists_poly_matrices_for_piece {K : Type} [Field K] {N e n : ℕ}
    (U : GradedSubspace K N e) {V : QuotGradedSubspace U} (b : BasisLift V n) (j : ℕ)
    (P_j : Submodule K U.quotRing) [FiniteDimensional K P_j]
    (hP_j : ∀ x ∈ P_j, IsQuotForm U j x) :
    ∃ (d_j M_j p_j : ℕ)
      (A_j : Matrix (Fin d_j) (Fin M_j) (MvPolynomial (Fin n) K))
      (Aug_j : Matrix (Fin d_j) (Fin (M_j + p_j)) (MvPolynomial (Fin n) K)),
      ∀ γ : Fin n → K,
        Module.finrank K (P_j.map (gradedQuotMap U b γ).toLinearMap) +
          (A_j.map (MvPolynomial.eval γ)).rank =
        (Aug_j.map (MvPolynomial.eval γ)).rank := by
  classical
  let H_j := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K j
  have : FiniteDimensional K H_j := finiteDimensional_homogeneousSubmodule_aux K (N + 1) j
  let d_j := Module.finrank K H_j
  obtain ⟨e_j, M_j, A_j, hA_j⟩ := exists_poly_matrix_for_idealSlice U b j
  let p_j := Module.finrank K P_j
  let pBasis := Module.finBasis K P_j
  let liftS (s : Fin p_j) : MvPolynomial (Fin N) K := (hP_j (pBasis s).1 (pBasis s).2).choose
  have hlift_hom : ∀ s, (liftS s).IsHomogeneous j :=
    fun s => (hP_j (pBasis s).1 (pBasis s).2).choose_spec.1
  have hlift_map : ∀ s, U.quotMap (liftS s) = (pBasis s).1 :=
    fun s => (hP_j (pBasis s).1 (pBasis s).2).choose_spec.2
  let qVec (s : Fin p_j) : H_j :=
    ⟨MvPolynomial.rename Fin.castSucc (liftS s),
      MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.castSucc) (hlift_hom s)⟩
  let Q_j : Submodule K H_j := Submodule.span K (Set.range qVec)
  let Aug_j : Matrix (Fin d_j) (Fin (M_j + p_j)) (MvPolynomial (Fin n) K) :=
    Matrix.of fun r c =>
      match finSumFinEquiv.symm c with
      | Sum.inl c₁ => A_j r c₁
      | Sum.inr s => MvPolynomial.C (e_j (qVec s) r)
  refine ⟨d_j, M_j, p_j, A_j, Aug_j, fun γ => ?_⟩
  let I_j : Submodule K H_j := gradedQuotIdealSlice U b γ j
  have hI_rank : Module.finrank K I_j = (A_j.map (MvPolynomial.eval γ)).rank := by
    rw [← finrank_span_range_col_eq_rank, ← hA_j γ]
    exact (e_j.submoduleMap I_j).finrank_eq
  have hAug_span : (I_j ⊔ Q_j).map e_j.toLinearMap =
      Submodule.span K (Set.range (Aug_j.map (MvPolynomial.eval γ)).col) := by
    rw [Submodule.map_sup, hA_j γ, Submodule.map_span, ← Submodule.span_union]
    congr 1
    ext v
    simp only [Set.mem_union, Set.mem_range, Set.mem_image, LinearEquiv.coe_coe]
    constructor
    · rintro (⟨c₁, rfl⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩)
      · refine ⟨finSumFinEquiv (Sum.inl c₁), ?_⟩
        ext r; simp [Aug_j]
      · refine ⟨finSumFinEquiv (Sum.inr s), ?_⟩
        ext r; simp [Aug_j]
    · rintro ⟨c, rfl⟩
      cases hc : finSumFinEquiv.symm c with
      | inl c₁ =>
        left
        refine ⟨c₁, ?_⟩
        ext r; simp [Aug_j, hc]
      | inr s =>
        right
        refine ⟨qVec s, ⟨s, rfl⟩, ?_⟩
        ext r; simp [Aug_j, hc]
  have hAug_rank : Module.finrank K ↥(I_j ⊔ Q_j) = (Aug_j.map (MvPolynomial.eval γ)).rank := by
    rw [← finrank_span_range_col_eq_rank, ← hAug_span]
    exact (e_j.submoduleMap (I_j ⊔ Q_j)).finrank_eq
  let f : H_j →ₗ[K] (gradedQuotSpace U b γ).quotRing :=
    (gradedQuotSpace U b γ).quotMap.toLinearMap.comp H_j.subtype
  have hker_f : LinearMap.ker f = I_j := by
    ext ⟨p, hp⟩
    simp only [LinearMap.mem_ker, Submodule.coe_subtype, I_j, gradedQuotIdealSlice,
      Submodule.mem_comap, Submodule.restrictScalars_mem]
    change (gradedQuotSpace U b γ).quotMap p = 0 ↔ p ∈ (gradedQuotSpace U b γ).ideal
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hQ_map : Q_j.map f = P_j.map (gradedQuotMap U b γ).toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨xQ, hxQ, rfl⟩
      refine Submodule.span_induction (p := fun y _ => f y ∈ P_j.map (gradedQuotMap U b γ).toLinearMap)
        ?_ (by simp) (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
        (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hxQ
      rintro _ ⟨s, rfl⟩
      refine ⟨(pBasis s).1, (pBasis s).2, ?_⟩
      change gradedQuotMap U b γ (pBasis s).1 =
        (gradedQuotSpace U b γ).quotMap (MvPolynomial.rename Fin.castSucc (liftS s))
      rw [← hlift_map s]
      rfl
    · rintro _ ⟨y, hy, rfl⟩
      have hy_val : y = ∑ s, pBasis.repr ⟨y, hy⟩ s • (pBasis s).1 := by
        have h := congrArg Subtype.val (pBasis.sum_repr ⟨y, hy⟩).symm
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
      let xQ : H_j := ∑ s, pBasis.repr ⟨y, hy⟩ s • qVec s
      have hxQ : xQ ∈ Q_j :=
        Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      refine ⟨xQ, hxQ, ?_⟩
      change f xQ = gradedQuotMap U b γ y
      rw [hy_val, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, map_smul]
      congr 1
      change (gradedQuotSpace U b γ).quotMap (MvPolynomial.rename Fin.castSucc (liftS s)) =
        gradedQuotMap U b γ (pBasis s).1
      rw [← hlift_map s]
      rfl
  have hrn := finrank_map_add_ker_eq_sup f Q_j
  rw [hQ_map, hker_f, hI_rank, hAug_rank] at hrn
  exact hrn

/-! ## 3. Separating Points on a Zariski-Open `Ω₀ ⊆ Z(H)` -/

/-- Exact stars-and-bars finset `{f : Fin n → ℕ | ∑ i, f i ≤ r}`. -/
private noncomputable def finSumLeFinsetHyp (n r : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (r + 1))).filter (fun f => ∑ i, f i ≤ r)

private lemma mem_finSumLeFinsetHyp {n r : ℕ} {f : Fin n → ℕ} :
    f ∈ finSumLeFinsetHyp n r ↔ ∑ i, f i ≤ r := by
  simp only [finSumLeFinsetHyp, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hi : f i ≤ ∑ j, f j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma card_finSumLeFinsetHyp (n r : ℕ) :
    (finSumLeFinsetHyp n r).card = (n + r).choose r := by
  induction n generalizing r with
  | zero =>
    have h1 : finSumLeFinsetHyp 0 r = {Fin.elim0} := by
      ext f
      simp only [mem_finSumLeFinsetHyp, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl; simp
    rw [h1, Finset.card_singleton, zero_add, Nat.choose_self]
  | succ n ihn =>
    induction r with
    | zero =>
      have h1 : finSumLeFinsetHyp (n + 1) 0 = {fun _ => 0} := by
        ext f
        simp only [mem_finSumLeFinsetHyp, Finset.mem_singleton, Nat.le_zero,
          Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
        constructor
        · intro h; ext i; exact h i
        · rintro rfl _; rfl
      rw [h1, Finset.card_singleton, Nat.choose_zero_right]
    | succ r ihr =>
      let S0 := (finSumLeFinsetHyp (n + 1) (r + 1)).filter (fun f => f 0 = 0)
      let S1 := (finSumLeFinsetHyp (n + 1) (r + 1)).filter (fun f => f 0 ≠ 0)
      have hpart : (finSumLeFinsetHyp (n + 1) (r + 1)).card = S0.card + S1.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
        congr 1; ext f; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hS0 : S0.card = (finSumLeFinsetHyp n (r + 1)).card := by
        refine Finset.card_bij (fun f _ => fun i : Fin n => f i.succ) ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter, mem_finSumLeFinsetHyp] at hf
          rw [mem_finSumLeFinsetHyp]
          have hs := Fin.sum_univ_succ f
          omega
        · intro f₁ hf₁ f₂ hf₂ heq
          rw [Finset.mem_filter] at hf₁ hf₂
          ext i
          refine Fin.cases ?_ (fun j => congrFun heq j) i
          rw [hf₁.2, hf₂.2]
        · intro g hg
          rw [mem_finSumLeFinsetHyp] at hg
          refine ⟨Fin.cons 0 g, ?_, by ext j; simp⟩
          rw [Finset.mem_filter, mem_finSumLeFinsetHyp, Fin.sum_univ_succ]
          exact ⟨by simpa using hg, by simp⟩
      have hS1 : S1.card = (finSumLeFinsetHyp (n + 1) r).card := by
        refine Finset.card_bij (fun f _ => Fin.cons (f 0 - 1) (fun i => f i.succ)) ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter, mem_finSumLeFinsetHyp] at hf
          rw [mem_finSumLeFinsetHyp, Fin.sum_univ_succ]
          have hs := Fin.sum_univ_succ f
          have hpos : 1 ≤ f 0 := Nat.pos_of_ne_zero hf.2
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · intro f₁ hf₁ f₂ hf₂ heq
          rw [Finset.mem_filter] at hf₁ hf₂
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · have h0 := congrFun heq 0
            simp only [Fin.cons_zero] at h0
            have h1 : 1 ≤ f₁ 0 := Nat.pos_of_ne_zero hf₁.2
            have h2 : 1 ≤ f₂ 0 := Nat.pos_of_ne_zero hf₂.2
            omega
          · simpa using congrFun heq j.succ
        · intro g hg
          rw [mem_finSumLeFinsetHyp] at hg
          refine ⟨Fin.cons (g 0 + 1) (fun i => g i.succ), ?_, ?_⟩
          · rw [Finset.mem_filter, mem_finSumLeFinsetHyp, Fin.sum_univ_succ]
            have hs := Fin.sum_univ_succ g
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact ⟨by omega, Nat.succ_ne_zero _⟩
          · ext i; refine Fin.cases (by simp) (fun j => by simp) i
      rw [hpart, hS0, hS1, ihn (r + 1), ihr]
      have h1 : n + 1 + (r + 1) = (n + r + 1) + 1 := by omega
      have h2 : n + (r + 1) = n + r + 1 := by omega
      have h3 : n + 1 + r = n + r + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (n + r + 1) r, add_comm]

/-- Subspace of polynomials in `MvPolynomial (Fin n) K` of total degree at most `m`. -/
private noncomputable def degLeSubmodule (K : Type) [Field K] (n m : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K ((fun f => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (1 : K)) ''
    (finSumLeFinsetHyp n m : Set (Fin n → ℕ)))

private lemma finiteDimensional_degLeSubmodule (K : Type) [Field K] (n m : ℕ) :
    FiniteDimensional K (degLeSubmodule K n m) :=
  FiniteDimensional.span_of_finite K ((Finset.finite_toSet _).image _)

private lemma finrank_degLeSubmodule_le (K : Type) [Field K] (n m : ℕ) :
    Module.finrank K (degLeSubmodule K n m) ≤ (n + m).choose m := by
  classical
  have hset : ((fun f => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (1 : K)) ''
      (finSumLeFinsetHyp n m : Set (Fin n → ℕ))) =
      ((finSumLeFinsetHyp n m).image
        (fun f => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (1 : K)) :
          Set (MvPolynomial (Fin n) K)) := by
    simp [Finset.coe_image]
  calc
    Module.finrank K (degLeSubmodule K n m) ≤
        ((finSumLeFinsetHyp n m).image
          (fun f => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (1 : K))).card := by
      rw [degLeSubmodule, hset]
      simpa using finrank_span_le_card ((finSumLeFinsetHyp n m).image
        (fun f => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (1 : K)) :
          Set (MvPolynomial (Fin n) K))
    _ ≤ (finSumLeFinsetHyp n m).card := Finset.card_image_le
    _ = (n + m).choose m := card_finSumLeFinsetHyp n m

private lemma one_mem_degLeSubmodule (K : Type) [Field K] (n m : ℕ) :
    (1 : MvPolynomial (Fin n) K) ∈ degLeSubmodule K n m := by
  refine Submodule.subset_span ?_
  refine ⟨fun _ => 0, Finset.mem_coe.mpr (mem_finSumLeFinsetHyp.mpr (by simp)), ?_⟩
  dsimp only
  have h0 : Finsupp.equivFunOnFinite.symm (fun _ : Fin n => 0) = 0 := by ext i; rfl
  rw [h0, MvPolynomial.monomial_zero']
  rfl

private lemma mem_degLeSubmodule_of_weightedHomogeneous {K : Type} [Field K] {n m k : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (hk : k ≤ m)
    {Q : MvPolynomial (Fin n) K} (hQ : Q.IsWeightedHomogeneous w k) :
    Q ∈ degLeSubmodule K n m := by
  classical
  rw [Q.as_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  have hwt : Finsupp.weight w α = k := hQ (MvPolynomial.mem_support_iff.mp hα)
  have hsum_le : ∑ i : Fin n, α i ≤ m := by
    have h1 : ∑ i : Fin n, α i ≤ ∑ i : Fin n, α i * w i :=
      Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (hw i)
    have h2 : ∑ i : Fin n, α i * w i = k := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, mul_comm] using hwt
    omega
  have hmon : MvPolynomial.monomial α (Q.coeff α) =
      Q.coeff α • MvPolynomial.monomial α (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨fun i => α i, Finset.mem_coe.mpr (mem_finSumLeFinsetHyp.mpr hsum_le), ?_⟩
  dsimp only
  congr 2
  exact Finsupp.equivFunOnFinite.symm_apply_apply α

/-- Pick at most `(n + m).choose m` points on `Z(H) \ Z(g₀)` separating `K[v]_{≤ m}` modulo `(H)`. -/
private lemma exists_separating_points_on {K : Type} [Field K] [IsAlgClosed K] {n m : ℕ}
    {H g₀ : MvPolynomial (Fin n) K} (hH : Irreducible H)
    (hg₀ : g₀ ∉ Ideal.span ({H} : Set (MvPolynomial (Fin n) K))) :
    ∃ (s : ℕ) (γs : Fin s → (Fin n → K)),
      s ≤ (n + m).choose m ∧
      (∀ t : Fin s, MvPolynomial.eval (γs t) H = 0 ∧ MvPolynomial.eval (γs t) g₀ ≠ 0) ∧
      (∀ Q ∈ degLeSubmodule K n m,
        (∀ t : Fin s, MvPolynomial.eval (γs t) Q = 0) →
        Q ∈ Ideal.span ({H} : Set (MvPolynomial (Fin n) K))) := by
  classical
  let I_H : Ideal (MvPolynomial (Fin n) K) := Ideal.span ({H} : Set (MvPolynomial (Fin n) K))
  let W := degLeSubmodule K n m
  have : FiniteDimensional K W := finiteDimensional_degLeSubmodule K n m
  let J : Submodule K (MvPolynomial (Fin n) K) := W ⊓ I_H.restrictScalars K
  have hPrime : I_H.IsPrime := (Ideal.span_singleton_prime hH.ne_zero).mpr hH.prime
  suffices hind : ∀ (d : ℕ) (S : Submodule K (MvPolynomial (Fin n) K)),
      J ≤ S → S ≤ W → Module.finrank K S - Module.finrank K J ≤ d →
      ∃ (s : ℕ) (γs : Fin s → (Fin n → K)),
        s ≤ d ∧
        (∀ t : Fin s, MvPolynomial.eval (γs t) H = 0 ∧ MvPolynomial.eval (γs t) g₀ ≠ 0) ∧
        (∀ Q ∈ S, (∀ t : Fin s, MvPolynomial.eval (γs t) Q = 0) → Q ∈ I_H) by
    have hle : Module.finrank K W - Module.finrank K J ≤ (n + m).choose m :=
      le_trans (Nat.sub_le _ _) (finrank_degLeSubmodule_le K n m)
    exact hind ((n + m).choose m) W inf_le_left le_rfl hle
  intro d
  induction d with
  | zero =>
    intro S hJS hSW hd0
    have : FiniteDimensional K S :=
      Module.Finite.of_injective (Submodule.inclusion hSW) (Submodule.inclusion_injective hSW)
    have hSJ : S = J := by
      have hfin : Module.finrank K S ≤ Module.finrank K J := by omega
      exact (Submodule.eq_of_le_of_finrank_le hJS hfin).symm
    refine ⟨0, Fin.elim0, le_rfl, fun t => Fin.elim0 t, fun Q hQ _ => ?_⟩
    rw [hSJ] at hQ
    exact hQ.2
  | succ d ih =>
    intro S hJS hSW hd
    have : FiniteDimensional K S :=
      Module.Finite.of_injective (Submodule.inclusion hSW) (Submodule.inclusion_injective hSW)
    by_cases hsub : S ≤ I_H.restrictScalars K
    · exact ⟨0, Fin.elim0, Nat.zero_le _, fun t => Fin.elim0 t, fun Q hQ _ => hsub hQ⟩
    · have hne : ∃ Q₀ ∈ S, Q₀ ∉ I_H := by
        by_contra hall
        push Not at hall
        exact hsub hall
      rcases hne with ⟨Q₀, hQ₀S, hQ₀I⟩
      have hQg : Q₀ * g₀ ∉ I_H := fun hmem => by
        rcases hPrime.mem_or_mem hmem with h | h
        · exact hQ₀I h
        · exact hg₀ h
      have hgen : ForGeneralOn K H (fun γ => MvPolynomial.eval γ (Q₀ * g₀) ≠ 0) :=
        ⟨Q₀ * g₀, hQg, fun _ _ h => h⟩
      rcases forGeneralOn_exists hH hgen with ⟨γ_new, hγH, hγQg⟩
      rw [map_mul] at hγQg
      have hγQ₀ : MvPolynomial.eval γ_new Q₀ ≠ 0 := left_ne_zero_of_mul hγQg
      have hγg₀ : MvPolynomial.eval γ_new g₀ ≠ 0 := right_ne_zero_of_mul hγQg
      let S' : Submodule K (MvPolynomial (Fin n) K) :=
        S ⊓ LinearMap.ker (MvPolynomial.aeval (R := K) γ_new).toLinearMap
      have hJS' : J ≤ S' := by
        refine le_inf hJS ?_
        intro Q hQJ
        show MvPolynomial.aeval γ_new Q = 0
        have hQI : Q ∈ I_H := hQJ.2
        rw [Ideal.mem_span_singleton] at hQI
        rcases hQI with ⟨q, rfl⟩
        rw [map_mul]
        have : MvPolynomial.aeval γ_new H = 0 := by
          simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hγH
        rw [this, zero_mul]
      have hS'lt : S' < S := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        have hmem : Q₀ ∈ S' := heq.symm ▸ hQ₀S
        have hker : MvPolynomial.aeval γ_new Q₀ = 0 := hmem.2
        exact hγQ₀ (by simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hker)
      have hfin_lt : Module.finrank K S' < Module.finrank K S :=
        Submodule.finrank_lt_finrank_of_lt hS'lt
      have hJ_le_S' : Module.finrank K J ≤ Module.finrank K S' :=
        Submodule.finrank_mono hJS'
      have hd' : Module.finrank K S' - Module.finrank K J ≤ d := by omega
      rcases ih S' hJS' (le_trans inf_le_left hSW) hd' with ⟨s', γs', hs', hγs', hsep'⟩
      refine ⟨s' + 1, Fin.cons γ_new γs', Nat.succ_le_succ hs', ?_, ?_⟩
      · intro t
        refine Fin.cases ⟨hγH, hγg₀⟩ hγs' t
      · intro Q hQS hQ0
        have hQ_new : MvPolynomial.eval γ_new Q = 0 := by
          simpa using hQ0 0
        have hQS' : Q ∈ S' := ⟨hQS, by
          show MvPolynomial.aeval γ_new Q = 0
          simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hQ_new⟩
        exact hsep' Q hQS' (fun t => by simpa using hQ0 t.succ)

/-! ## 4. Weighted-Homogeneous Divisibility and Multi-Evaluation Injectivity -/

private lemma weightedHomogeneousComponent_eq_zero_of_ne {K : Type} [Field K] {n d k : ℕ}
    {w : Fin n → ℕ} {p : MvPolynomial (Fin n) K} (hp : p.IsWeightedHomogeneous w d) (hdk : d ≠ k) :
    MvPolynomial.weightedHomogeneousComponent w k p = 0 := by
  ext m
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hm
  · by_contra hne
    have h1 := hp hne
    omega
  · rfl

private lemma weightedHomogeneousComponent_mul_of_isWeightedHomogeneous {K : Type} [Field K]
    {n d r : ℕ} {w : Fin n → ℕ} {H : MvPolynomial (Fin n) K}
    (hH : H.IsWeightedHomogeneous w d) (A : MvPolynomial (Fin n) K) :
    MvPolynomial.weightedHomogeneousComponent w (d + r) (H * A) =
      H * MvPolynomial.weightedHomogeneousComponent w r A := by
  classical
  let D := (A.support.image (fun m => Finsupp.weight w m)).sup id + r
  have hA_eq : A = ∑ t ∈ Finset.range (D + 1), MvPolynomial.weightedHomogeneousComponent w t A := by
    ext m
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases hm : m ∈ A.support
    · have hle : Finsupp.weight w m ≤ D := by
        have h1 : Finsupp.weight w m ∈ A.support.image (fun m => Finsupp.weight w m) :=
          Finset.mem_image_of_mem _ hm
        have h2 : Finsupp.weight w m ≤ (A.support.image (fun m => Finsupp.weight w m)).sup id :=
          Finset.le_sup (f := id) h1
        omega
      rw [Finset.sum_ite_eq (Finset.range (D + 1)) (Finsupp.weight w m)]
      simp [Finset.mem_range.mpr (by omega : Finsupp.weight w m < D + 1)]
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      symm
      refine Finset.sum_eq_zero fun t _ => by simp
  conv_lhs => rw [hA_eq, Finset.mul_sum, map_sum]
  have hterm : ∀ t : ℕ,
      MvPolynomial.weightedHomogeneousComponent w (d + r)
        (H * MvPolynomial.weightedHomogeneousComponent w t A) =
        if t = r then H * MvPolynomial.weightedHomogeneousComponent w t A else 0 := by
    intro t
    have hhom : (H * MvPolynomial.weightedHomogeneousComponent w t A).IsWeightedHomogeneous w (d + t) :=
      hH.mul (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous t A)
    by_cases ht : t = r
    · subst ht
      simp only [↓reduceIte]
      have hcomp := MvPolynomial.weightedHomogeneousComponent_of_mem (m := d + t) hhom
      simpa using hcomp
    · simp only [ht, ↓reduceIte]
      exact weightedHomogeneousComponent_eq_zero_of_ne hhom (by omega)
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.range (D + 1)) r]
  simp [Finset.mem_range.mpr (by omega : r < D + 1)]

/-- If `H` is nonzero `w`-weighted-homogeneous of degree `d` and divides `w`-weighted-homogeneous `Q`
of degree `k < d`, then `Q = 0`. -/
private lemma weightedHomogeneous_dvd_eq_zero_of_lt {K : Type} [Field K] {n d k : ℕ}
    {w : Fin n → ℕ} {H Q : MvPolynomial (Fin n) K}
    (hH : H.IsWeightedHomogeneous w d) (hH0 : H ≠ 0)
    (hQ : Q.IsWeightedHomogeneous w k) (hdvd : H ∣ Q) (hk : k < d) : Q = 0 := by
  rcases hdvd with ⟨A, rfl⟩
  suffices hA : A = 0 by simp [hA]
  ext m
  rw [AddMonoidAlgebra.coeff_zero]
  have hcomp := weightedHomogeneousComponent_mul_of_isWeightedHomogeneous (r := Finsupp.weight w m) hH A
  have hzero : MvPolynomial.weightedHomogeneousComponent w (d + Finsupp.weight w m) (H * A) = 0 :=
    weightedHomogeneousComponent_eq_zero_of_ne hQ (by omega)
  rw [hzero] at hcomp
  have hAm0 : MvPolynomial.weightedHomogeneousComponent w (Finsupp.weight w m) A = 0 :=
    (mul_eq_zero.mp hcomp.symm).resolve_left hH0
  have := congrArg (fun p => p.coeff m) hAm0
  simpa [MvPolynomial.coeff_weightedHomogeneousComponent] using this

/-- If `H` is nonzero `w`-weighted-homogeneous of degree `d` (`w i ≥ 1`) and divides
`w`-weighted-homogeneous `Q` of degree `d`, then `Q = C c * H`. -/
private lemma weightedHomogeneous_dvd_eq_C_mul_of_eq {K : Type} [Field K] {n d : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) {H Q : MvPolynomial (Fin n) K}
    (hH : H.IsWeightedHomogeneous w d) (hH0 : H ≠ 0)
    (hQ : Q.IsWeightedHomogeneous w d) (hdvd : H ∣ Q) :
    ∃ c : K, Q = MvPolynomial.C c * H := by
  rcases hdvd with ⟨A, rfl⟩
  refine ⟨A.coeff 0, ?_⟩
  have hA : A = MvPolynomial.C (A.coeff 0) := by
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · have hwt_pos : 0 < Finsupp.weight w m := by
        have hne : ∃ i : Fin n, m i ≠ 0 := by
          by_contra hall; push Not at hall
          exact hm (Finsupp.ext fun i => (hall i).symm)
        rcases hne with ⟨i, hi⟩
        have h1 : m i * w i ≤ ∑ j : Fin n, m j * w j :=
          Finset.single_le_sum (f := fun j => m j * w j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h2 : 0 < m i * w i := Nat.mul_pos (Nat.pos_of_ne_zero hi) (hw i)
        have h3 : Finsupp.weight w m = ∑ j : Fin n, m j * w j := by
          simp [Finsupp.weight_apply, Finsupp.sum_fintype, mul_comm]
        omega
      have hcomp := weightedHomogeneousComponent_mul_of_isWeightedHomogeneous (r := Finsupp.weight w m) hH A
      have hzero : MvPolynomial.weightedHomogeneousComponent w (d + Finsupp.weight w m) (H * A) = 0 :=
        weightedHomogeneousComponent_eq_zero_of_ne hQ (by omega)
      rw [hzero] at hcomp
      have hAm0 : MvPolynomial.weightedHomogeneousComponent w (Finsupp.weight w m) A = 0 :=
        (mul_eq_zero.mp hcomp.symm).resolve_left hH0
      have := congrArg (fun p => p.coeff m) hAm0
      simpa [MvPolynomial.coeff_weightedHomogeneousComponent] using this
  conv_lhs => rw [hA]
  rw [mul_comm]

/-- `aeval` of a `w`-weighted-homogeneous polynomial of degree `k` in homogeneous forms of degrees
`w i` is a homogeneous form of degree `k`. -/
private lemma isQuotForm_aeval_weightedHomogeneous {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) {ι : Type*} [Fintype ι]
    (f : ι → U.quotRing) (w : ι → ℕ) (hf : ∀ i, IsQuotForm U (w i) (f i))
    {k : ℕ} {P : MvPolynomial ι K} (hP : P.IsWeightedHomogeneous w k) :
    IsQuotForm U k (MvPolynomial.aeval f P) := by
  classical
  let lf (i : ι) : MvPolynomial (Fin N) K := (hf i).choose
  have hlf_hom : ∀ i, (lf i).IsHomogeneous (w i) := fun i => (hf i).choose_spec.1
  have hlf_map : ∀ i, U.quotMap (lf i) = f i := fun i => (hf i).choose_spec.2
  refine ⟨MvPolynomial.aeval lf P, ?_, ?_⟩
  · rw [P.as_sum, map_sum]
    refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin N) K k) fun α hα => ?_
    have hwt : Finsupp.weight w α = k := hP (MvPolynomial.mem_support_iff.mp hα)
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
    have hprod_hom : (α.prod fun i (r : ℕ) =>
        (MvPolynomial.aeval lf (MvPolynomial.X i : MvPolynomial ι K)) ^ r).IsHomogeneous k := by
      rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => by simp)]
      have hsum : ∑ i : ι, α i * w i = k := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, mul_comm] using hwt
      rw [← hsum]
      exact MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => by
        simpa [MvPolynomial.aeval_X, mul_comm] using (hlf_hom i).pow (α i)
    simpa [MvPolynomial.algebraMap_eq] using
      (MvPolynomial.isHomogeneous_C (Fin N) (P.coeff α)).mul hprod_hom
  · rw [← AlgHom.comp_apply]
    have hcomp : U.quotMap.comp (MvPolynomial.aeval lf) = MvPolynomial.aeval f := by
      ext i
      simp [hlf_map]
    rw [hcomp]

/-- Action of `gradedQuotMap U b γ` on a basis element `U.quotMap (b.poly i)`. -/
private lemma gradedQuotMap_basisLift_poly {K : Type} [Field K] {N e n : ℕ}
    (U : GradedSubspace K N e) {V : QuotGradedSubspace U} (b : BasisLift V n)
    (γ : Fin n → K) (i : Fin n) :
    gradedQuotMap U b γ (U.quotMap (b.poly i)) =
      γ i • (gradedQuotVar U b γ) ^ ((b.deg i).val + 1) := by
  have hsub : gradedQuotMap U b γ (U.quotMap (b.poly i)) -
      γ i • (gradedQuotVar U b γ) ^ ((b.deg i).val + 1) = 0 := by
    change (gradedQuotSpace U b γ).quotMap (MvPolynomial.rename Fin.castSucc (b.poly i)) -
      γ i • ((gradedQuotSpace U b γ).quotMap (MvPolynomial.X (Fin.last N))) ^ ((b.deg i).val + 1) = 0
    rw [← map_pow, ← map_smul, ← map_sub]
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.subset_span (Submodule.mem_iSup_of_mem (b.deg i) (Submodule.mem_sup_right ?_))
    refine Submodule.subset_span ⟨i, rfl, ?_⟩
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact sub_eq_zero.mp hsub

/-- Action of `gradedQuotMap U b γ` on a `w_V`-weighted-homogeneous polynomial in `b`. -/
private lemma gradedQuotMap_aeval_weightedHomogeneous {K : Type} [Field K] {N e n k : ℕ}
    (U : GradedSubspace K N e) {V : QuotGradedSubspace U} (b : BasisLift V n)
    (γ : Fin n → K) {Q : MvPolynomial (Fin n) K}
    (hQ : Q.IsWeightedHomogeneous (fun i => (b.deg i).val + 1) k) :
    gradedQuotMap U b γ (MvPolynomial.aeval (fun i => U.quotMap (b.poly i)) Q) =
      (MvPolynomial.eval γ Q) • (gradedQuotVar U b γ) ^ k := by
  classical
  let w_V : Fin n → ℕ := fun i => (b.deg i).val + 1
  rw [Q.as_sum, map_sum, map_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hwt : Finsupp.weight w_V α = k := hQ (MvPolynomial.mem_support_iff.mp hα)
  have hsum : ∑ i : Fin n, ((b.deg i).val + 1) * α i = k := by
    simpa [w_V, Finsupp.weight_apply, Finsupp.sum_fintype, mul_comm] using hwt
  simp only [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.eval_C,
    map_finsuppProd, AlgHom.commutes]
  rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => by simp)]
  rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => by simp)]
  simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X, map_pow,
    gradedQuotMap_basisLift_poly, smul_pow, Finset.prod_smul, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    hsum]
  rw [← Algebra.smul_def, smul_smul, mul_comm]

/-- `V.Disjoint X'` implies `V.toSubmodule ⊓ X'.toSubmodule = ⊥` (since both are graded). -/
private lemma toSubmodule_inf_eq_bot_of_disjoint {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V X' : QuotGradedSubspace U} (hDisj : V.Disjoint X') :
    V.toSubmodule ⊓ X'.toSubmodule = ⊥ := by
  rw [eq_bot_iff]
  intro r ⟨hrV, hrX⟩
  rw [Submodule.mem_bot]
  have hdecomp : ∀ x ∈ V.toSubmodule,
      (∀ i : Fin e, quotHomogComp U (i.val + 1) x ∈ V.piece i) ∧
      x = ∑ i : Fin e, quotHomogComp U (i.val + 1) x := by
    intro x hx
    rw [QuotGradedSubspace.toSubmodule] at hx
    refine Submodule.iSup_induction (motive := fun y =>
      (∀ i : Fin e, quotHomogComp U (i.val + 1) y ∈ V.piece i) ∧
      y = ∑ i : Fin e, quotHomogComp U (i.val + 1) y) (p := V.piece) hx ?_ ?_ ?_
    · intro j y hy
      refine ⟨fun i => ?_, ?_⟩
      · rw [quotHomogComp_of_isQuotForm_aux U (V.isQuotForm j y hy)]
        by_cases hji : j = i
        · subst hji; simp [hy]
        · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          simp [hne]
      · simp_rw [quotHomogComp_of_isQuotForm_aux U (V.isQuotForm j y hy)]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have hne : j.val ≠ i.val := fun h => hij (Fin.ext h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
    · exact ⟨fun _ => by simp, by simp⟩
    · intro y z ⟨hy1, hy2⟩ ⟨hz1, hz2⟩
      refine ⟨fun i => by rw [map_add]; exact add_mem (hy1 i) (hz1 i), ?_⟩
      simp_rw [map_add, Finset.sum_add_distrib, ← hy2, ← hz2]
  have hdecompX : ∀ x ∈ X'.toSubmodule, ∀ i : Fin e, quotHomogComp U (i.val + 1) x ∈ X'.piece i := by
    intro x hx
    rw [QuotGradedSubspace.toSubmodule] at hx
    refine Submodule.iSup_induction (motive := fun y =>
      ∀ i : Fin e, quotHomogComp U (i.val + 1) y ∈ X'.piece i) (p := X'.piece) hx ?_ ?_ ?_
    · intro j y hy i
      rw [quotHomogComp_of_isQuotForm_aux U (X'.isQuotForm j y hy)]
      by_cases hji : j = i
      · subst hji; simp [hy]
      · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [hne]
    · intro _; simp
    · intro y z hy hz i; rw [map_add]; exact add_mem (hy i) (hz i)
  rcases hdecomp r hrV with ⟨hrV_i, hr_sum⟩
  rw [hr_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hmem : quotHomogComp U (i.val + 1) r ∈ V.piece i ⊓ X'.piece i :=
    ⟨hrV_i i, hdecompX r hrX i⟩
  rw [hDisj i, Submodule.mem_bot] at hmem
  exact hmem

/-- Core Step 3: any homogeneous form `F ∈ P_sub` of degree `j ≤ m` killed by all separating points
`γs t` must be `0`. -/
private lemma eval_lifting_hypersurface_homog_zero {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d m n s : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e) (hmd : m ≤ d)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} (b : BasisLift V n)
    (hV : V.IsLiftedStrong (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 1)))
    {H_poly : MvPolynomial (Fin n) K} (hH_irred : Irreducible H_poly)
    (hH_w : H_poly.IsWeightedHomogeneous (fun i => (b.deg i).val + 1) d)
    {P_sub : Submodule K U.quotRing}
    (hP_disj : P_sub ⊓ Submodule.span K
      ({MvPolynomial.aeval (fun i => U.quotMap (b.poly i)) H_poly} : Set U.quotRing) = ⊥)
    (γs : Fin s → (Fin n → K))
    (hsep : ∀ Q ∈ degLeSubmodule K n m,
      (∀ t : Fin s, MvPolynomial.eval (γs t) Q = 0) →
      Q ∈ Ideal.span ({H_poly} : Set (MvPolynomial (Fin n) K)))
    {j : ℕ} (hj : j ≤ m) {F : U.quotRing} (hF_P : F ∈ P_sub) (hF_hom : IsQuotForm U j F)
    (hF_kill : ∀ t : Fin s, gradedQuotMap U b (γs t) F = 0) : F = 0 := by
  classical
  have he : 1 ≤ e := by omega
  have hs_pos : 0 < s := by
    by_contra hs0
    have h1_mem : (1 : MvPolynomial (Fin n) K) ∈ Ideal.span ({H_poly} : Set (MvPolynomial (Fin n) K)) :=
      hsep 1 (one_mem_degLeSubmodule K n m) (fun t => absurd t.isLt (by omega))
    rw [Ideal.mem_span_singleton] at h1_mem
    exact hH_irred.not_isUnit (isUnit_of_dvd_one h1_mem)
  by_cases hj0 : j = 0
  · subst hj0
    rcases (isQuotForm_zero_iff U F).mp hF_hom with ⟨c, rfl⟩
    have h0 := hF_kill ⟨0, hs_pos⟩
    rw [AlgHom.commutes] at h0
    have hc : c = 0 := algebraMap_quotRing_injective (gradedQuotSpace U b (γs ⟨0, hs_pos⟩))
      (by simpa using h0)
    simp [hc]
  have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero hj0
  let j_idx : Fin e := ⟨j - 1, by omega⟩
  have hj_idx : j_idx.val + 1 = j := by dsimp [j_idx]; omega
  let X_F : QuotGradedSubspace U := {
    piece := fun i => if i = j_idx then Submodule.span K ({F} : Set U.quotRing) else ⊥
    isQuotForm := fun i r hr => by
      by_cases hi : i = j_idx
      · subst hi
        simp only [↓reduceIte, Submodule.mem_span_singleton] at hr
        rcases hr with ⟨c, rfl⟩
        rcases hF_hom with ⟨p, hp, rfl⟩
        exact ⟨c • p, hj_idx.symm ▸ Submodule.smul_mem (MvPolynomial.homogeneousSubmodule _ _ _) c hp,
          map_smul _ _ _⟩
      · simp only [hi, ↓reduceIte, Submodule.mem_bot] at hr
        subst hr
        exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
  }
  have hXF_dim : vecLe X_F.dimSeq (vecLeDeg e d 1) := by
    intro i
    change Module.finrank K (X_F.piece i) ≤ if i.val + 1 ≤ d then 1 else 0
    by_cases hi : i = j_idx
    · subst hi
      have hle_d : j_idx.val + 1 ≤ d := by omega
      have hpiece : X_F.piece j_idx = Submodule.span K ({F} : Set U.quotRing) := by
        simp [X_F]
      rw [hpiece]
      simp only [hle_d, ↓reduceIte]
      by_cases hF0 : F = 0
      · subst hF0
        rw [Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le _
      · rw [finrank_span_singleton hF0]
    · have hpiece : X_F.piece i = ⊥ := by simp [X_F, hi]
      rw [hpiece, finrank_bot]
      exact Nat.zero_le _
  have hG_asc : IsAscending (strengthTrans B (degBasisVec e 1)) := by
    intro δ₁ δ₂ hδ i
    exact hB.1 _ _ (fun k => Nat.add_le_add_right (hδ k) _) i
  have hreg := (regPair_spec hG_asc (vecLeDeg e d 1)).2.2.2.2 K N hN U V X_F hV hXF_dim
  rcases hreg with ⟨X', hDisj, hVX_strong, hsub_alg, _, _, _⟩
  have hF_in_alg : F ∈ (V.sup X').subalgebra := by
    refine hsub_alg (Algebra.subset_adjoin ?_)
    exact Submodule.mem_iSup_of_mem j_idx (Submodule.mem_sup_right (by
      change F ∈ if j_idx = j_idx then Submodule.span K ({F} : Set U.quotRing) else ⊥
      simp))
  obtain ⟨m', bX, _⟩ := exists_basisLift U X'
  let v_b : Fin n → U.quotRing := fun i => U.quotMap (b.poly i)
  let x : Fin m' → U.quotRing := fun l => U.quotMap (bX.poly l)
  let w_V : Fin n → ℕ := fun i => (b.deg i).val + 1
  let w_X : Fin m' → ℕ := fun l => (bX.deg l).val + 1
  let w_VX : Fin n ⊕ Fin m' → ℕ := Sum.elim w_V w_X
  have hx_mem : ∀ l, x l ∈ (V.sup X').piece (bX.deg l) :=
    fun l => Submodule.mem_sup_right (bX.mem_piece l)
  have hDisj_sub : V.toSubmodule ⊓ X'.toSubmodule = ⊥ :=
    toSubmodule_inf_eq_bot_of_disjoint hDisj
  have hvx_li : LinearIndependent K (Sum.elim v_b x) := by
    rw [linearIndependent_iff']
    intro S c hc
    let SL : Finset (Fin n) := S.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    let SR : Finset (Fin m') := S.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
    have hsplit : ∑ i ∈ SL, c (Sum.inl i) • v_b i + ∑ l ∈ SR, c (Sum.inr l) • x l = 0 := by
      have h1 : ∑ z ∈ S, c z • Sum.elim v_b x z =
          ∑ i ∈ SL, c (Sum.inl i) • v_b i + ∑ l ∈ SR, c (Sum.inr l) • x l := by
        have hdisj_S : Disjoint (SL.image Sum.inl) (SR.image Sum.inr) := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          cases h
        have hunion : S = SL.image Sum.inl ∪ SR.image Sum.inr := by
          ext z; cases z with
          | inl i => simp [SL]
          | inr l => simp [SR]
        rw [hunion, Finset.sum_union hdisj_S, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
        rfl
      rw [← h1, hc]
    have hsumL_V : ∑ i ∈ SL, c (Sum.inl i) • v_b i ∈ V.toSubmodule :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem (b.deg i) (b.mem_piece i))
    have hsumR_X : ∑ l ∈ SR, c (Sum.inr l) • x l ∈ X'.toSubmodule :=
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem (bX.deg l) (bX.mem_piece l))
    have hsumL_0 : ∑ i ∈ SL, c (Sum.inl i) • v_b i = 0 := by
      have hmem : ∑ i ∈ SL, c (Sum.inl i) • v_b i ∈ V.toSubmodule ⊓ X'.toSubmodule := by
        refine ⟨hsumL_V, ?_⟩
        have heq : ∑ i ∈ SL, c (Sum.inl i) • v_b i = -(∑ l ∈ SR, c (Sum.inr l) • x l) :=
          eq_neg_of_add_eq_zero_left hsplit
        rw [heq]; exact neg_mem hsumR_X
      rw [hDisj_sub, Submodule.mem_bot] at hmem
      exact hmem
    have hsumR_0 : ∑ l ∈ SR, c (Sum.inr l) • x l = 0 := by
      rw [hsumL_0, zero_add] at hsplit; exact hsplit
    intro z hz
    cases z with
    | inl i =>
      exact linearIndependent_iff'.mp b.linIndep SL (fun i => c (Sum.inl i)) hsumL_0 i
        (Finset.mem_preimage.mpr hz)
    | inr l =>
      exact linearIndependent_iff'.mp bX.linIndep SR (fun l => c (Sum.inr l)) hsumR_0 l
        (Finset.mem_preimage.mpr hz)
  have hvx_span : Submodule.span K (Set.range (Sum.elim v_b x)) = (V.sup X').toSubmodule := by
    rw [Set.Sum.elim_range, Submodule.span_union, b.span_eq, bX.span_eq]
    simp only [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]
  have hF_range : F ∈ (MvPolynomial.aeval (R := K) (Sum.elim v_b x)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    have hA_eq : Algebra.adjoin K (Set.range (Sum.elim v_b x)) = (V.sup X').subalgebra := by
      rw [QuotGradedSubspace.subalgebra, ← hvx_span]
      apply le_antisymm
      · exact Algebra.adjoin_mono Submodule.subset_span
      · refine Algebra.adjoin_le fun y hy => ?_
        refine Submodule.span_induction (p := fun y _ => y ∈ Algebra.adjoin K (Set.range (Sum.elim v_b x)))
          (fun _ h => Algebra.subset_adjoin h) (zero_mem _) (fun _ _ _ _ => add_mem)
          (fun c _ _ h => Subalgebra.smul_mem _ h c) hy
    rwa [hA_eq]
  rcases hF_range with ⟨P_raw, hP_raw⟩
  change MvPolynomial.aeval (Sum.elim v_b x) P_raw = F at hP_raw
  let P_j : MvPolynomial (Fin n ⊕ Fin m') K := MvPolynomial.weightedHomogeneousComponent w_VX j P_raw
  have hPj_w : P_j.IsWeightedHomogeneous w_VX j :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous j P_raw
  have hPj_eval : MvPolynomial.aeval (Sum.elim v_b x) P_j = F := by
    let D := (P_raw.support.image (fun m => Finsupp.weight w_VX m)).sup id + j
    have hP_eq : P_raw = ∑ k ∈ Finset.range (D + 1),
        MvPolynomial.weightedHomogeneousComponent w_VX k P_raw := by
      ext m
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      by_cases hm : m ∈ P_raw.support
      · have hle : Finsupp.weight w_VX m ≤ D := by
          have h1 : Finsupp.weight w_VX m ∈ P_raw.support.image (fun m => Finsupp.weight w_VX m) :=
            Finset.mem_image_of_mem _ hm
          have h2 := Finset.le_sup (f := id) h1
          dsimp only [id] at h2
          omega
        rw [Finset.sum_ite_eq (Finset.range (D + 1)) (Finsupp.weight w_VX m)]
        simp [Finset.mem_range.mpr (by omega : Finsupp.weight w_VX m < D + 1)]
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        symm
        refine Finset.sum_eq_zero fun k _ => by simp
    have hcomp_F : quotHomogComp U j F = F := (isQuotForm_iff_quotHomogComp U j F).mp hF_hom
    rw [← hcomp_F, ← hP_raw, hP_eq, map_sum, map_sum]
    have hterm : ∀ k ∈ Finset.range (D + 1),
        quotHomogComp U j (MvPolynomial.aeval (Sum.elim v_b x)
          (MvPolynomial.weightedHomogeneousComponent w_VX k P_raw)) =
        if k = j then MvPolynomial.aeval (Sum.elim v_b x) P_j else 0 := by
      intro k _
      have hhom : IsQuotForm U k (MvPolynomial.aeval (Sum.elim v_b x)
          (MvPolynomial.weightedHomogeneousComponent w_VX k P_raw)) :=
        isQuotForm_aeval_weightedHomogeneous U (Sum.elim v_b x) w_VX
          (fun z => by cases z with
            | inl i => exact ⟨b.poly i, b.isHomogeneous i, rfl⟩
            | inr l => exact ⟨bX.poly l, bX.isHomogeneous l, rfl⟩)
          (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k P_raw)
      rw [quotHomogComp_of_isQuotForm_aux U hhom]
      by_cases hkj : k = j
      · subst hkj; simp [P_j]
      · simp [hkj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (D + 1)) j]
    simp [Finset.mem_range.mpr (by omega : j < D + 1)]
  -- Fiberwise decomposition of `P_j` by its `Fin m'` exponent `rightPart μ`.
  let leftPart (μ : Fin n ⊕ Fin m' →₀ ℕ) : Fin n →₀ ℕ :=
    μ.comapDomain Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
  let rightPart (μ : Fin n ⊕ Fin m' →₀ ℕ) : Fin m' →₀ ℕ :=
    μ.comapDomain Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
  have hwt_split : ∀ μ : Fin n ⊕ Fin m' →₀ ℕ,
      Finsupp.weight w_VX μ = Finsupp.weight w_V (leftPart μ) + Finsupp.weight w_X (rightPart μ) := by
    intro μ
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.weight_apply,
      Finsupp.sum_fintype _ _ (fun _ => by simp),
      Finsupp.sum_fintype _ _ (fun _ => by simp),
      Finsupp.sum_fintype _ _ (fun _ => by simp),
      Fintype.sum_sum_type]
    rfl
  let suppR : Finset (Fin m' →₀ ℕ) := P_j.support.image rightPart
  let Q (α : Fin m' →₀ ℕ) : MvPolynomial (Fin n) K :=
    ∑ μ ∈ P_j.support.filter (fun μ => rightPart μ = α), MvPolynomial.monomial (leftPart μ) (P_j.coeff μ)
  -- Each `Q α` for `α ∈ suppR` is `w_V`-weighted-homogeneous of degree `j - weight w_X α`.
  have hQ_wt_le : ∀ α ∈ suppR, Finsupp.weight w_X α ≤ j := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨μ, hμ, rfl⟩
    have h1 := hPj_w (MvPolynomial.mem_support_iff.mp hμ)
    rw [hwt_split] at h1
    omega
  have hQ_hom : ∀ α ∈ suppR, (Q α).IsWeightedHomogeneous w_V (j - Finsupp.weight w_X α) := by
    intro α hα
    refine Submodule.sum_mem (MvPolynomial.weightedHomogeneousSubmodule K w_V _) fun μ hμ => ?_
    rcases Finset.mem_filter.mp hμ with ⟨hμ_supp, hμ_r⟩
    have h1 := hPj_w (MvPolynomial.mem_support_iff.mp hμ_supp)
    rw [hwt_split, hμ_r] at h1
    have hdeg : Finsupp.weight w_V (leftPart μ) = j - Finsupp.weight w_X α := by omega
    exact MvPolynomial.isWeightedHomogeneous_monomial w_V (leftPart μ) (P_j.coeff μ) hdeg
  -- Expansion of `F` as `∑ α ∈ suppR, aeval v_b (Q α) * ∏ l, x l ^ (α l)`.
  have hF_expand : F = ∑ α ∈ suppR,
      MvPolynomial.aeval v_b (Q α) * ∏ l : Fin m', x l ^ (α l) := by
    rw [← hPj_eval, P_j.as_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := rightPart) (t := suppR)
        (fun μ hμ => Finset.mem_image_of_mem rightPart hμ), map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμ_r : rightPart μ = α := (Finset.mem_filter.mp hμ).2
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_C, map_finsuppProd, map_finsuppProd, mul_assoc]
    congr 1
    rw [Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ => by simp),
      Finsupp.prod_of_support_subset (leftPart μ) (Finset.subset_univ _) _ (fun _ _ => by simp),
      Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [map_pow, MvPolynomial.aeval_X, Sum.elim_inl, leftPart]
      rfl
    · refine Finset.prod_congr rfl fun l _ => ?_
      have hrl : μ (Sum.inr l) = α l := by
        rw [← hμ_r]; rfl
      simp [hrl]
  -- Apply `gradedQuotMap U b (γs t)` and `factorial_closure_gradedQuot` to deduce `eval (γs t) (Q α) = 0`.
  have hQ_vanish : ∀ α ∈ suppR, ∀ t : Fin s, MvPolynomial.eval (γs t) (Q α) = 0 := by
    intro α hα t
    have hLe_VX : V.Le (V.sup X') := fun i => le_sup_left
    have hAlgInd := (factorial_closure_gradedQuot hN he hB b hLe_VX x bX.deg hx_mem
      hvx_li hvx_span hVX_strong (γs t)).1
    let φ := gradedQuotMap U b (γs t)
    let z := gradedQuotVar U b (γs t)
    let gens : Option (Fin m') → (gradedQuotSpace U b (γs t)).quotRing :=
      Option.elim' z (fun l => φ (x l))
    let liftMon (α' : Fin m' →₀ ℕ) : Option (Fin m') →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Option.elim' (j - Finsupp.weight w_X α') (fun l => α' l))
    have hliftMon_inj : Function.Injective liftMon := by
      intro α₁ α₂ heq
      ext l
      exact DFunLike.congr_fun heq (some l)
    let R_t : MvPolynomial (Option (Fin m')) K :=
      ∑ α' ∈ suppR, MvPolynomial.monomial (liftMon α') (MvPolynomial.eval (γs t) (Q α'))
    have hRt_eval : MvPolynomial.aeval gens R_t = 0 := by
      have h0 : φ F = 0 := hF_kill t
      rw [← h0, hF_expand, map_sum, map_sum]
      refine Finset.sum_congr rfl fun α' hα' => ?_
      rw [map_mul, gradedQuotMap_aeval_weightedHomogeneous U b (γs t) (hQ_hom α' hα'),
        map_prod, MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd,
        Finsupp.prod_of_support_subset (liftMon α') (Finset.subset_univ _) _ (fun _ _ => by simp),
        Fintype.prod_option]
      simp only [MvPolynomial.aeval_X, gens, Option.elim'_none, Option.elim'_some, map_pow]
      have hnone : liftMon α' none = j - Finsupp.weight w_X α' := rfl
      have hsome : ∀ l : Fin m', liftMon α' (some l) = α' l := fun _ => rfl
      simp only [hnone, hsome]
      rw [← Algebra.smul_def, smul_mul_assoc]
    have hRt_zero : R_t = 0 := by
      have hinj : Function.Injective (MvPolynomial.aeval gens) :=
        algebraicIndependent_iff_injective_aeval.mp hAlgInd
      exact hinj (by rw [hRt_eval, map_zero])
    have hcoeff := congrArg (fun p => p.coeff (liftMon α)) hRt_zero
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    simp_rw [MvPolynomial.coeff_monomial] at hcoeff
    have hsum_single : (∑ α' ∈ suppR, if liftMon α' = liftMon α then MvPolynomial.eval (γs t) (Q α') else 0) =
        MvPolynomial.eval (γs t) (Q α) := by
      rw [Finset.sum_eq_single α]
      · simp
      · intro α' _ hne
        have : liftMon α' ≠ liftMon α := fun h => hne (hliftMon_inj h)
        simp [this]
      · intro h; exact absurd hα h
    rw [hsum_single] at hcoeff
    exact hcoeff
  -- By separation on `γs`, every `Q α` (`α ∈ suppR`) lies in `Ideal.span {H_poly}`.
  have hQ_dvd : ∀ α ∈ suppR, H_poly ∣ Q α := by
    intro α hα
    have hmem : Q α ∈ Ideal.span ({H_poly} : Set (MvPolynomial (Fin n) K)) :=
      hsep (Q α)
        (mem_degLeSubmodule_of_weightedHomogeneous (fun i => by simp [w_V])
          (by omega) (hQ_hom α hα))
        (hQ_vanish α hα)
    exact Ideal.mem_span_singleton.mp hmem
  -- Weight comparison kills every `α ≠ 0`, and handles `α = 0` via `j < d` or `hP_disj`.
  have hQ_zero_ne : ∀ α ∈ suppR, α ≠ 0 → Q α = 0 := by
    intro α hα hα0
    have hwtX_pos : 0 < Finsupp.weight w_X α := by
      have hne : ∃ l : Fin m', α l ≠ 0 := by
        by_contra hall; push Not at hall
        exact hα0 (Finsupp.ext hall)
      rcases hne with ⟨l, hl⟩
      have h1 : α l * w_X l ≤ ∑ l' : Fin m', α l' * w_X l' :=
        Finset.single_le_sum (f := fun l' => α l' * w_X l') (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      have h2 : 0 < α l * w_X l := Nat.mul_pos (Nat.pos_of_ne_zero hl) (by simp [w_X])
      have h3 : Finsupp.weight w_X α = ∑ l' : Fin m', α l' * w_X l' := by
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, mul_comm]
      omega
    exact weightedHomogeneous_dvd_eq_zero_of_lt hH_w hH_irred.ne_zero (hQ_hom α hα)
      (hQ_dvd α hα) (by omega)
  by_cases h0mem : (0 : Fin m' →₀ ℕ) ∈ suppR
  · have hF_eq0 : F = MvPolynomial.aeval v_b (Q 0) := by
      rw [hF_expand, Finset.sum_eq_single (0 : Fin m' →₀ ℕ)]
      · simp
      · intro α hα hα0
        rw [hQ_zero_ne α hα hα0, map_zero, zero_mul]
      · intro h; exact absurd h0mem h
    by_cases hjd : j < d
    · have hQ0 : Q 0 = 0 :=
        weightedHomogeneous_dvd_eq_zero_of_lt hH_w hH_irred.ne_zero (by simpa using hQ_hom 0 h0mem)
          (hQ_dvd 0 h0mem) hjd
      rw [hF_eq0, hQ0, map_zero]
    · have hjeq : j = d := by omega
      have hQ0_hom : (Q 0).IsWeightedHomogeneous w_V d := by
        simpa [hjeq] using hQ_hom 0 h0mem
      rcases weightedHomogeneous_dvd_eq_C_mul_of_eq (fun i => by simp) hH_w hH_irred.ne_zero
          hQ0_hom (hQ_dvd 0 h0mem) with ⟨c, hc⟩
      have hF_span : F ∈ Submodule.span K ({MvPolynomial.aeval v_b H_poly} : Set U.quotRing) := by
        rw [hF_eq0, hc, map_mul, MvPolynomial.aeval_C, ← Algebra.smul_def]
        exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
      have hbot : F ∈ P_sub ⊓ Submodule.span K ({MvPolynomial.aeval v_b H_poly} : Set U.quotRing) :=
        ⟨hF_P, hF_span⟩
      rw [hP_disj, Submodule.mem_bot] at hbot
      exact hbot
  · rw [hF_expand]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hα0 : α ≠ 0 := fun h => h0mem (h ▸ hα)
    rw [hQ_zero_ne α hα hα0, map_zero, zero_mul]

/-! ## 5. Assembly of `eval_lifting_hypersurface_impl` -/

/-- Direct-sum `finrank` additivity for subspaces supported in distinct homogeneous degrees `0..m`. -/
private lemma finrank_iSup_homog {K : Type} [Field K] {N e m : ℕ}
    (U : GradedSubspace K N e) (Q : Fin (m + 1) → Submodule K U.quotRing)
    [∀ j, FiniteDimensional K (Q j)]
    (hQ : ∀ j, ∀ x ∈ Q j, IsQuotForm U j.val x) :
    Module.finrank K ↥(⨆ j : Fin (m + 1), Q j) = ∑ j : Fin (m + 1), Module.finrank K (Q j) := by
  have hdisj_all : ∀ j : Fin (m + 1), Disjoint (Q j) (⨆ (k : Fin (m + 1)) (_ : k ≠ j), Q k) := by
    intro j
    rw [Submodule.disjoint_def]
    intro x hx₁ hx₂
    have hcomp1 : quotHomogComp U j.val x = x := (isQuotForm_iff_quotHomogComp U j.val x).mp (hQ j x hx₁)
    have hcomp2 : quotHomogComp U j.val x = 0 := by
      refine Submodule.iSup_induction (motive := fun y => quotHomogComp U j.val y = 0)
        (p := fun k => ⨆ (_ : k ≠ j), Q k) hx₂ ?_ (by simp) (fun _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      intro k y hy
      refine Submodule.iSup_induction (motive := fun z => quotHomogComp U j.val z = 0)
        (p := fun (_ : k ≠ j) => Q k) hy ?_ (by simp) (fun _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      intro hkj z hz
      rw [quotHomogComp_of_isQuotForm_aux U (hQ k z hz)]
      have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      simp [hne]
    rw [← hcomp1, hcomp2]
  suffices hfin : ∀ s : Finset (Fin (m + 1)),
      Module.finrank K ↥(⨆ j ∈ s, Q j) = ∑ j ∈ s, Module.finrank K (Q j) by
    have huniv : (⨆ j ∈ (Finset.univ : Finset (Fin (m + 1))), Q j) = ⨆ j : Fin (m + 1), Q j := by
      simp
    rw [← huniv, hfin Finset.univ]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (Q a) (⨆ j ∈ t, Q j) := by
      have hle : (⨆ j ∈ t, Q j) ≤ ⨆ (j : Fin (m + 1)) (_ : j ≠ a), Q j := by
        refine iSup₂_le fun j hj => ?_
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        exact le_iSup₂_of_le j hja le_rfl
      exact (hdisj_all a).mono_right hle
    have hfd_t : FiniteDimensional K ↥(⨆ j ∈ t, Q j) := by
      have : ∀ s' : Finset (Fin (m + 1)), FiniteDimensional K ↥(⨆ j ∈ s', Q j) := by
        intro s'
        induction s' using Finset.induction_on with
        | empty =>
          have hbot : (⨆ j ∈ (∅ : Finset (Fin (m + 1))), Q j) = ⊥ := by simp
          rw [hbot]; infer_instance
        | @insert b u _ ihu => rw [Finset.iSup_insert]; infer_instance
      exact this t
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Q a) (⨆ j ∈ t, Q j)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsum
    rw [hsum, ih]

/-- **Lemma 2.4(ii) (Hypersurface Evaluation Lifting)**: For irreducible `H ∈ K[V]_d` (`d ≥ 2`),
and a finite-dimensional subspace `𝒫 ⊆ R_{≤ m}` (`m ≤ d`) spanned by forms with
`𝒫 ∩ K·H = 0`, for Zariski-general `γ ∈ Z(H)` we have
`(m + n).choose m * finrank (φ_{V,γ}(𝒫)) ≥ finrank 𝒫`. -/
theorem eval_lifting_hypersurface {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d m n : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e) (hmd : m ≤ d)
    (hOS24 : OS24Theorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} (b : BasisLift V n)
    (hV : V.IsLiftedStrong (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 1)))
    (H_poly : MvPolynomial (Fin n) K) (hH_irred : Irreducible H_poly)
    (hH_hom : IsQuotForm U d (MvPolynomial.aeval (fun i => U.quotMap (b.poly i)) H_poly))
    (P_sub : Submodule K U.quotRing) [FiniteDimensional K P_sub]
    (hP_span : ∃ S : Set U.quotRing,
      (∀ F ∈ S, ∃ dF, dF ≤ m ∧ IsQuotForm U dF F) ∧ Submodule.span K S = P_sub)
    (hP_disj : P_sub ⊓ Submodule.span K
      ({MvPolynomial.aeval (fun i => U.quotMap (b.poly i)) H_poly} : Set U.quotRing) = ⊥) :
    ForGeneralOn K H_poly fun γ =>
      Module.finrank K P_sub ≤
        (n + m).choose m * Module.finrank K (P_sub.map (gradedQuotMap U b γ).toLinearMap) := by
  classical
  have _ := hOS24
  have he : 1 ≤ e := by omega
  -- Step 0a: `H_poly` is `w_V`-weighted-homogeneous of degree `d` (by algebraic independence of `b`).
  have hG_asc : IsAscending (strengthTrans B (degBasisVec e 1)) := by
    intro δ₁ δ₂ hδ i
    exact hB.1 _ _ (fun k => Nat.add_le_add_right (hδ k) _) i
  have hV_B : V.IsLiftedStrong B := by
    intro L hmap hdim i
    refine ⟨(U.sup L).isHomogeneous i, fun F hF hF0 hcol => ?_⟩
    have hstrong := (hV L hmap hdim i).2 F hF hF0
    have hle1 : B (U.sup L).dimSeq i ≤ (strengthTrans B (degBasisVec e 1)) (U.sup L).dimSeq i :=
      hB.1 _ _ (fun k => Nat.le_add_right _ _) i
    have hle2 : (strengthTrans B (degBasisVec e 1)) (U.sup L).dimSeq i ≤
        regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 1) (U.sup L).dimSeq i :=
      (regPair_spec hG_asc (vecLeDeg e d 1)).2.2.2.1 _ i
    have hle : B (U.sup L).dimSeq i ≤
        regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 1) (U.sup L).dimSeq i :=
      le_trans hle1 hle2
    rcases hcol with ⟨G, degG, hdegG, hmem⟩
    refine hstrong ⟨fun j => if h : j.val < B (U.sup L).dimSeq i then G ⟨j.val, h⟩ else 0,
      fun j => if h : j.val < B (U.sup L).dimSeq i then degG ⟨j.val, h⟩ else 1, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs with hj
      · exact hdegG ⟨j.val, hj⟩
      · refine ⟨le_rfl, ?_, MvPolynomial.isHomogeneous_zero _ _ _⟩
        have h1lt : 1 < i.val + 1 := by
          rcases hF0 with _
          by_contra h1
          by_cases hB0 : B (U.sup L).dimSeq i = 0
          · have hspan0 : Ideal.span (Set.range G) = ⊥ := by
              rw [Ideal.span_eq_bot]
              rintro _ ⟨k, rfl⟩
              exact absurd k.isLt (by omega)
            rw [hspan0, Ideal.mem_bot] at hmem
            exact hF0 hmem
          · have hk := (hdegG ⟨0, Nat.pos_of_ne_zero hB0⟩)
            omega
        exact h1lt
    · refine Ideal.span_mono ?_ hmem
      rintro _ ⟨k, rfl⟩
      refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hle⟩, ?_⟩
      simp [k.isLt]
  have hAlgInd_V : AlgebraicIndependent K (fun i => U.quotMap (b.poly i)) :=
    (prime_extension_and_factorial_closure hN he hB b hV_B).1
  let w_V : Fin n → ℕ := fun i => (b.deg i).val + 1
  have hH_w : H_poly.IsWeightedHomogeneous w_V d := by
    let D := (H_poly.support.image (fun m => Finsupp.weight w_V m)).sup id + d
    have hH_eq : H_poly = ∑ k ∈ Finset.range (D + 1),
        MvPolynomial.weightedHomogeneousComponent w_V k H_poly := by
      ext m
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      by_cases hm : m ∈ H_poly.support
      · have hle : Finsupp.weight w_V m ≤ D := by
          have h1 : Finsupp.weight w_V m ∈ H_poly.support.image (fun m => Finsupp.weight w_V m) :=
            Finset.mem_image_of_mem _ hm
          have h2 := Finset.le_sup (f := id) h1
          dsimp only [id] at h2
          omega
        rw [Finset.sum_ite_eq (Finset.range (D + 1)) (Finsupp.weight w_V m)]
        simp [Finset.mem_range.mpr (by omega : Finsupp.weight w_V m < D + 1)]
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        symm
        refine Finset.sum_eq_zero fun k _ => by simp
    have haeval_eq : MvPolynomial.aeval (fun i => U.quotMap (b.poly i))
        (MvPolynomial.weightedHomogeneousComponent w_V d H_poly) =
        MvPolynomial.aeval (fun i => U.quotMap (b.poly i)) H_poly := by
      have hcomp := (isQuotForm_iff_quotHomogComp U d _).mp hH_hom
      conv_rhs => rw [← hcomp, hH_eq]
      rw [map_sum, map_sum]
      have hterm : ∀ k ∈ Finset.range (D + 1),
          quotHomogComp U d (MvPolynomial.aeval (fun i => U.quotMap (b.poly i))
            (MvPolynomial.weightedHomogeneousComponent w_V k H_poly)) =
          if k = d then MvPolynomial.aeval (fun i => U.quotMap (b.poly i))
            (MvPolynomial.weightedHomogeneousComponent w_V d H_poly) else 0 := by
        intro k _
        have hhom := isQuotForm_aeval_weightedHomogeneous U (fun i => U.quotMap (b.poly i)) w_V
          (fun i => ⟨b.poly i, b.isHomogeneous i, rfl⟩)
          (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k H_poly)
        rw [quotHomogComp_of_isQuotForm_aux U hhom]
        by_cases hkd : k = d
        · subst hkd; simp
        · simp [hkd]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (D + 1)) d]
      simp [Finset.mem_range.mpr (by omega : d < D + 1)]
    have hcomp_eq : MvPolynomial.weightedHomogeneousComponent w_V d H_poly = H_poly :=
      (algebraicIndependent_iff_injective_aeval.mp hAlgInd_V) haeval_eq
    rw [← hcomp_eq]
    exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d H_poly
  -- Step 0b: Decompose `P_sub = ⨆ j : Fin (m + 1), P j` into homogeneous pieces.
  rcases hP_span with ⟨S, hS_hom, hS_span⟩
  let P : Fin (m + 1) → Submodule K U.quotRing :=
    fun j => Submodule.span K { F ∈ S | IsQuotForm U j.val F }
  have hP_hom : ∀ j, ∀ x ∈ P j, IsQuotForm U j.val x := by
    intro j x hx
    refine Submodule.span_induction (p := fun y _ => IsQuotForm U j.val y)
      (fun _ hy => (Set.mem_ofPred_eq ▸ hy).2) ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
      (fun _ _ _ _ ⟨p₁, hp₁, h1⟩ ⟨p₂, hp₂, h2⟩ => ⟨p₁ + p₂, hp₁.add hp₂, by rw [map_add, h1, h2]⟩)
      (fun c _ _ ⟨p, hp, h1⟩ => ⟨c • p, Submodule.smul_mem (MvPolynomial.homogeneousSubmodule _ _ _) c hp,
        by rw [map_smul, h1]⟩) hx
  have hP_le : ∀ j, P j ≤ P_sub := fun j => by
    rw [← hS_span]
    exact Submodule.span_mono fun _ h => h.1
  have hP_sup : (⨆ j : Fin (m + 1), P j) = P_sub := by
    apply le_antisymm
    · exact iSup_le hP_le
    · rw [← hS_span, Submodule.span_le]
      intro F hFS
      rcases hS_hom F hFS with ⟨dF, hdF_le, hdF_hom⟩
      exact Submodule.mem_iSup_of_mem ⟨dF, by omega⟩ (Submodule.subset_span ⟨hFS, hdF_hom⟩)
  have hP_fd : ∀ j : Fin (m + 1), FiniteDimensional K (P j) := fun j =>
    Module.Finite.of_injective (Submodule.inclusion (hP_le j)) (Submodule.inclusion_injective (hP_le j))
  have hP_map_finrank : ∀ γ : Fin n → K,
      Module.finrank K (P_sub.map (gradedQuotMap U b γ).toLinearMap) =
        ∑ j : Fin (m + 1), Module.finrank K ((P j).map (gradedQuotMap U b γ).toLinearMap) := by
    intro γ
    rw [← hP_sup, Submodule.map_iSup]
    have : ∀ j, FiniteDimensional K ↥((P j).map (gradedQuotMap U b γ).toLinearMap) :=
      fun j =>
        have := hP_fd j
        Module.Finite.map (P j) (gradedQuotMap U b γ).toLinearMap
    exact finrank_iSup_homog (gradedQuotSpace U b γ)
      (fun j => (P j).map (gradedQuotMap U b γ).toLinearMap)
      (fun j _ ⟨x, hx, hx_eq⟩ => hx_eq ▸ isQuotForm_gradedQuotMap U b γ (hP_hom j x hx))
  -- Step 1: For each `j : Fin (m + 1)`, get polynomial matrices `A_j, Aug_j` and constant rank `r₀ j` on `Ω₀`.
  have hMat : ∀ j : Fin (m + 1),
      ∃ (d_j M_j p_j : ℕ)
        (A_j : Matrix (Fin d_j) (Fin M_j) (MvPolynomial (Fin n) K))
        (Aug_j : Matrix (Fin d_j) (Fin (M_j + p_j)) (MvPolynomial (Fin n) K)),
        ∀ γ : Fin n → K,
          Module.finrank K ((P j).map (gradedQuotMap U b γ).toLinearMap) +
            (A_j.map (MvPolynomial.eval γ)).rank =
          (Aug_j.map (MvPolynomial.eval γ)).rank :=
    fun j =>
      have := hP_fd j
      exists_poly_matrices_for_piece U b j.val (P j) (hP_hom j)
  let d_j (j : Fin (m + 1)) := (hMat j).choose
  let M_j (j : Fin (m + 1)) := (hMat j).choose_spec.choose
  let p_j (j : Fin (m + 1)) := (hMat j).choose_spec.choose_spec.choose
  let A_j (j : Fin (m + 1)) : Matrix (Fin (d_j j)) (Fin (M_j j)) (MvPolynomial (Fin n) K) :=
    (hMat j).choose_spec.choose_spec.choose_spec.choose
  let Aug_j (j : Fin (m + 1)) : Matrix (Fin (d_j j)) (Fin (M_j j + p_j j)) (MvPolynomial (Fin n) K) :=
    (hMat j).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hMat_eq : ∀ (j : Fin (m + 1)) (γ : Fin n → K),
      Module.finrank K ((P j).map (gradedQuotMap U b γ).toLinearMap) +
        ((A_j j).map (MvPolynomial.eval γ)).rank =
      ((Aug_j j).map (MvPolynomial.eval γ)).rank :=
    fun j γ => (hMat j).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec γ
  have hRank_const : ∀ j : Fin (m + 1),
      ∃ r₀ : ℕ, ForGeneralOn K H_poly (fun γ => ((A_j j).map (MvPolynomial.eval γ)).rank = r₀) := by
    intro j
    rcases exists_forGeneralOn_matrix_rank_eq hH_irred (A_j j) with ⟨r₀, _, hgen⟩
    exact ⟨r₀, hgen⟩
  let r₀ (j : Fin (m + 1)) := (hRank_const j).choose
  have hΩ₀_all : ForGeneralOn K H_poly
      (fun γ => ∀ j : Fin (m + 1), ((A_j j).map (MvPolynomial.eval γ)).rank = r₀ j) := by
    have := forGeneralOn_finset_all hH_irred (Finset.univ : Finset (Fin (m + 1)))
      (fun j γ => ((A_j j).map (MvPolynomial.eval γ)).rank = r₀ j)
      (fun j _ => (hRank_const j).choose_spec)
    rcases this with ⟨g, hg, h⟩
    exact ⟨g, hg, fun γ hγH hγg j => h γ hγH hγg j (Finset.mem_univ j)⟩
  rcases hΩ₀_all with ⟨g₀, hg₀, hΩ₀⟩
  -- Step 2: Pick `s ≤ (n + m).choose m` separating points `γs` in `Ω₀`.
  obtain ⟨s, γs, hs_le, hγs_Ω₀, hsep⟩ := exists_separating_points_on (m := m) hH_irred hg₀
  -- Step 3: Multi-evaluation `Ψ : P_sub →ₗ[K] ∀ t : Fin s, P_sub.map (φ_{γs t})` is injective.
  let Ψ : P_sub →ₗ[K] (∀ t : Fin s, ↥(P_sub.map (gradedQuotMap U b (γs t)).toLinearMap)) :=
    LinearMap.pi fun t =>
      { toFun := fun F => ⟨gradedQuotMap U b (γs t) F.1, ⟨F.1, F.2, rfl⟩⟩
        map_add' := fun _ _ => by ext; exact map_add _ _ _
        map_smul' := fun c _ => by ext; exact map_smul _ _ _ }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨F, hF_P⟩ hΨ0
    apply Subtype.ext
    change F = 0
    have hkill : ∀ t : Fin s, gradedQuotMap U b (γs t) F = 0 := by
      intro t
      have := congrArg (fun f => (f t).1) hΨ0
      exact this
    -- Decompose `F ∈ P_sub = ⨆ j, P j` into homogeneous pieces `quotHomogComp U j.val F ∈ P j`.
    have hF_decomp : (∀ j : Fin (m + 1), quotHomogComp U j.val F ∈ P j) ∧
        F = ∑ j : Fin (m + 1), quotHomogComp U j.val F := by
      have hmem : F ∈ ⨆ j : Fin (m + 1), P j := hP_sup.symm ▸ hF_P
      refine Submodule.iSup_induction (motive := fun y =>
        (∀ j : Fin (m + 1), quotHomogComp U j.val y ∈ P j) ∧
        y = ∑ j : Fin (m + 1), quotHomogComp U j.val y) (p := P) hmem ?_ ?_ ?_
      · intro k y hy
        refine ⟨fun j => ?_, ?_⟩
        · rw [quotHomogComp_of_isQuotForm_aux U (hP_hom k y hy)]
          by_cases hkj : k = j
          · subst hkj; simp [hy]
          · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
            simp [hne]
        · simp_rw [quotHomogComp_of_isQuotForm_aux U (hP_hom k y hy)]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            have hne : k.val ≠ j.val := fun h => hjk (Fin.ext h).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ k) h
      · exact ⟨fun _ => by simp, by simp⟩
      · intro y z ⟨hy1, hy2⟩ ⟨hz1, hz2⟩
        refine ⟨fun j => by rw [map_add]; exact add_mem (hy1 j) (hz1 j), ?_⟩
        simp_rw [map_add, Finset.sum_add_distrib, ← hy2, ← hz2]
    rw [hF_decomp.2]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hFj_P : quotHomogComp U j.val F ∈ P_sub := hP_le j (hF_decomp.1 j)
    have hFj_hom : IsQuotForm U j.val (quotHomogComp U j.val F) := hP_hom j _ (hF_decomp.1 j)
    have hFj_kill : ∀ t : Fin s, gradedQuotMap U b (γs t) (quotHomogComp U j.val F) = 0 := by
      intro t
      have h0 : quotHomogComp (gradedQuotSpace U b (γs t)) j.val (gradedQuotMap U b (γs t) F) = 0 := by
        rw [hkill t, map_zero]
      conv_lhs at h0 => rw [hF_decomp.2, map_sum, map_sum]
      have hsum_single : (∑ k : Fin (m + 1),
          quotHomogComp (gradedQuotSpace U b (γs t)) j.val
            (gradedQuotMap U b (γs t) (quotHomogComp U k.val F))) =
          gradedQuotMap U b (γs t) (quotHomogComp U j.val F) := by
        rw [Finset.sum_eq_single j]
        · exact (isQuotForm_iff_quotHomogComp _ j.val _).mp
            (isQuotForm_gradedQuotMap U b (γs t) hFj_hom)
        · intro k _ hkj
          rw [quotHomogComp_of_isQuotForm_aux _
            (isQuotForm_gradedQuotMap U b (γs t) (hP_hom k _ (hF_decomp.1 k)))]
          have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      rwa [hsum_single] at h0
    exact eval_lifting_hypersurface_homog_zero hN hd hde hmd hB b hV hH_irred hH_w hP_disj
      γs hsep (Nat.lt_succ_iff.mp j.isLt) hFj_P hFj_hom hFj_kill
  -- Step 4: Finrank additivity + pigeonhole gives `γ* ∈ Ω₀`; minor nonvanishing extends to `Ω₁ ⊆ Ω₀`.
  have : ∀ t : Fin s, FiniteDimensional K ↥(P_sub.map (gradedQuotMap U b (γs t)).toLinearMap) :=
    fun t => Module.Finite.map P_sub (gradedQuotMap U b (γs t)).toLinearMap
  have : ∀ t : Fin s, Module.Free K ↥(P_sub.map (gradedQuotMap U b (γs t)).toLinearMap) :=
    fun _ => Module.Free.of_divisionRing K _
  have hfin_le : Module.finrank K P_sub ≤
      ∑ t : Fin s, Module.finrank K (P_sub.map (gradedQuotMap U b (γs t)).toLinearMap) := by
    calc
      Module.finrank K P_sub ≤
          Module.finrank K (∀ t : Fin s, ↥(P_sub.map (gradedQuotMap U b (γs t)).toLinearMap)) :=
        LinearMap.finrank_le_finrank_of_injective hΨ_inj
      _ = ∑ t : Fin s, Module.finrank K (P_sub.map (gradedQuotMap U b (γs t)).toLinearMap) :=
        Module.finrank_pi_fintype K
  by_cases hs0 : s = 0
  · subst hs0
    have hP0 : Module.finrank K P_sub = 0 := by simpa using hfin_le
    refine ⟨1, ?_, fun γ _ _ => by simp [hP0]⟩
    intro h1
    rw [Ideal.mem_span_singleton] at h1
    exact hH_irred.not_isUnit (isUnit_of_dvd_one h1)
  · have hne_univ : (Finset.univ : Finset (Fin s)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hs0⟩, Finset.mem_univ _⟩
    have hex_t : ∃ t : Fin s,
        Module.finrank K P_sub ≤
          s * Module.finrank K (P_sub.map (gradedQuotMap U b (γs t)).toLinearMap) := by
      by_contra hall
      push Not at hall
      have hsum_lt : ∑ t : Fin s, s * Module.finrank K (P_sub.map (gradedQuotMap U b (γs t)).toLinearMap) <
          ∑ _t : Fin s, Module.finrank K P_sub :=
        Finset.sum_lt_sum_of_nonempty hne_univ fun t _ => hall t
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      have hmul : s * Module.finrank K P_sub ≤
          s * ∑ t : Fin s, Module.finrank K (P_sub.map (gradedQuotMap U b (γs t)).toLinearMap) :=
        Nat.mul_le_mul_left s hfin_le
      omega
    rcases hex_t with ⟨t_star, ht_star⟩
    let γ_star := γs t_star
    have hγ_star_H : MvPolynomial.eval γ_star H_poly = 0 := (hγs_Ω₀ t_star).1
    have hγ_star_g₀ : MvPolynomial.eval γ_star g₀ ≠ 0 := (hγs_Ω₀ t_star).2
    have hstar_bound : Module.finrank K P_sub ≤
        (n + m).choose m * Module.finrank K (P_sub.map (gradedQuotMap U b γ_star).toLinearMap) :=
      le_trans ht_star (Nat.mul_le_mul_right _ hs_le)
    have hAug_gen : ForGeneralOn K H_poly
        (fun γ => ∀ j : Fin (m + 1),
          ((Aug_j j).map (MvPolynomial.eval γ_star)).rank ≤ ((Aug_j j).map (MvPolynomial.eval γ)).rank) := by
      have := forGeneralOn_finset_all hH_irred (Finset.univ : Finset (Fin (m + 1)))
        (fun j γ => ((Aug_j j).map (MvPolynomial.eval γ_star)).rank ≤
          ((Aug_j j).map (MvPolynomial.eval γ)).rank)
        (fun j _ => forGeneralOn_matrix_rank_ge_of_point (Aug_j j) γ_star hγ_star_H)
      rcases this with ⟨g, hg, h⟩
      exact ⟨g, hg, fun γ hγH hγg j => h γ hγH hγg j (Finset.mem_univ j)⟩
    have hBoth := forGeneralOn_and hH_irred ⟨g₀, hg₀, hΩ₀⟩ hAug_gen
    rcases hBoth with ⟨g₁, hg₁, hΩ₁⟩
    refine ⟨g₁, hg₁, fun γ hγH hγg₁ => ?_⟩
    rcases hΩ₁ γ hγH hγg₁ with ⟨hA_eq, hAug_ge⟩
    have hmap_ge : Module.finrank K (P_sub.map (gradedQuotMap U b γ_star).toLinearMap) ≤
        Module.finrank K (P_sub.map (gradedQuotMap U b γ).toLinearMap) := by
      rw [hP_map_finrank γ_star, hP_map_finrank γ]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := hMat_eq j γ_star
      have h2 := hMat_eq j γ
      have hA_star : ((A_j j).map (MvPolynomial.eval γ_star)).rank = r₀ j :=
        hΩ₀ γ_star hγ_star_H hγ_star_g₀ j
      have hA_γ : ((A_j j).map (MvPolynomial.eval γ)).rank = r₀ j := hA_eq j
      have hAug := hAug_ge j
      omega
    exact le_trans hstar_bound (Nat.mul_le_mul_left _ hmap_ge)

end Depth4RankBound
