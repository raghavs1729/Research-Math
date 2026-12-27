import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The leading minors of a perturbed matrix in adapted block form (paper Lemma leadminor, corrected form)

In a basis adapted to `M₀` (first block: a complement of the radical, second block: the radical) the pencil of
Lemma schur2(c), after the first-order vanishing (a), is
`𝓛'(δ) = [[A + δ a, δ b], [δ c, 0]]` with `A` invertible (`r × r`). Put `Γ = −c A⁻¹ b` (the quadratic coefficient
of the Schur complement) and suppose `rank Γ ≤ β`, `q = r + β`. Then for **all** row and column selections `K, L`
of size `q`, `det 𝓛'_{K,L} = δ^{2β} u` with `u(0) = det (diag(A, Γ))_{K,L}` (`lead_block`).

This is the repaired Lemma leadminor (reader report G2): without `rank Γ ≤ β` the minors using fewer than `r` rows
of the first block differ. Proof: `𝓛' = D 𝓜 D` with `D = diag(1, δ)` and `𝓜 = [[A + δa, b], [c, 0]]`; a minor with
`k` rows and `l` columns in the second block is `δ^{k+l} det 𝓜_{K,L}`; injective selections have `k, l ≥ β`; if
`k = l = β` both sides are Schur complements after one reordering; if `k > β` (or `l > β`) the `k` rows of
`diag(A, Γ)_{K,L}` from the second block lie in a space of dimension `≤ rank Γ ≤ β`.
-/

open Matrix Polynomial

noncomputable section

namespace Claim4

variable {K : Type*} [Field K] {r s q β : ℕ}

/-- rows lying in a subspace of small dimension: the determinant vanishes -/
theorem det_eq_zero_of_rows_dep {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (P : Fin n → Prop) [DecidablePred P]
    (S : Submodule K (Fin n → K)) (hS : ∀ a, P a → M a ∈ S)
    (hcard : Module.finrank K S < Fintype.card {a // P a}) : M.det = 0 := by
  by_contra h
  have hli : LinearIndependent K M.row := Matrix.linearIndependent_rows_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h))
  have hli' : LinearIndependent K (fun a : {a // P a} => (⟨M a.1, hS a.1 a.2⟩ : S)) :=
    LinearIndependent.of_comp S.subtype (hli.comp _ Subtype.val_injective)
  have := hli'.fintype_card_le_finrank
  omega

/-- the scaling vector `D = diag(1, δ)` -/
def dvec : Fin r ⊕ Fin s → K[X] := Sum.elim (fun _ => 1) (fun _ => X)

/-- the number of positions of a selection in the second block -/
def nRight (L : Fin q → Fin r ⊕ Fin s) : ℕ := Fintype.card {a // (L a).isRight}

theorem prod_dvec (L : Fin q → Fin r ⊕ Fin s) : ∏ a, (dvec (L a) : K[X]) = X ^ nRight L := by
  classical
  have h : ∀ a, (dvec (L a) : K[X]) = if (L a).isRight then X else 1 := by
    intro a; cases L a <;> simp [dvec]
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, nRight, Fintype.card_subtype]

/-- a selection with exactly `β` positions in the second block, injective, of size `r + β`, is a reordering of
`inl ⊔ inr ∘ K''` -/
theorem exists_split (hq : q = r + β) (L : Fin q → Fin r ⊕ Fin s) (hL : Function.Injective L)
    (hn : nRight L = β) :
    ∃ (σ : Fin q ≃ Fin r ⊕ Fin β) (L'' : Fin β → Fin s), ∀ a, L a = Sum.map id L'' (σ a) := by
  classical
  set P : Fin q → Prop := fun a => (L a).isLeft = true
  have hR : Fintype.card {a // ¬ P a} = β := by
    rw [← hn, nRight]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => by simp [P])
  have hLc : Fintype.card {a // P a} = r := by
    have := Fintype.card_subtype_compl P
    rw [hR, Fintype.card_fin] at this
    have h2 : Fintype.card {a // P a} ≤ q := by
      simpa using Fintype.card_subtype_le P
    omega
  let fL : {a // P a} → Fin r := fun a => (L a.1).getLeft a.2
  have hfL : Function.Injective fL := by
    intro a a' h
    apply Subtype.ext
    apply hL
    rw [← Sum.inl_getLeft (L a.1) a.2, ← Sum.inl_getLeft (L a'.1) a'.2]
    exact congrArg Sum.inl h
  have hbij : Function.Bijective fL :=
    (Fintype.bijective_iff_injective_and_card fL).2 ⟨hfL, by rw [hLc, Fintype.card_fin]⟩
  let eL : {a // P a} ≃ Fin r := Equiv.ofBijective fL hbij
  let eR : {a // ¬ P a} ≃ Fin β := Fintype.equivFinOfCardEq hR
  have hright : ∀ a : {a // ¬ P a}, (L a.1).isRight = true := fun a => by
    have := a.2; simp only [P, Bool.not_eq_true, Sum.isLeft_eq_false] at this; exact this
  refine ⟨(Equiv.sumCompl P).symm.trans (Equiv.sumCongr eL eR),
    fun j => (L (eR.symm j).1).getRight (hright _), fun a => ?_⟩
  by_cases ha : P a
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos ha, Equiv.sumCongr_apply,
      Sum.map_inl, id]
    exact (Sum.inl_getLeft (L a) ha).symm
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg ha, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.symm_apply_apply]
    exact (Sum.inr_getRight (L a) (hright ⟨a, ha⟩)).symm

/-- an injective selection has at least `β` positions in the second block -/
theorem nRight_ge (hq : q = r + β) (L : Fin q → Fin r ⊕ Fin s) (hL : Function.Injective L) :
    β ≤ nRight L := by
  classical
  set P : Fin q → Prop := fun a => (L a).isLeft = true
  have h1 : Fintype.card {a // P a} ≤ r := by
    have := Fintype.card_le_of_injective (fun a : {a // P a} => (L a.1).getLeft a.2) (by
      intro a a' h
      apply Subtype.ext; apply hL
      rw [← Sum.inl_getLeft (L a.1) a.2, ← Sum.inl_getLeft (L a'.1) a'.2]
      exact congrArg Sum.inl h)
    simpa using this
  have h2 : nRight L = Fintype.card {a // ¬ P a} := by
    rw [nRight]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => by simp [P])
  have := Fintype.card_subtype_compl P
  rw [Fintype.card_fin] at this
  omega

/-- reordering rows and columns of a square selection changes the determinant by a sign independent of the
matrix -/
theorem det_reorder {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (σ τ : Fin n ≃ ι) (M : Matrix ι ι K) :
    (M.submatrix σ τ).det = (Equiv.Perm.sign (τ.trans σ.symm) : K) * M.det := by
  have : M.submatrix σ τ = (M.submatrix σ σ).submatrix id (τ.trans σ.symm) := by
    ext a b; simp
  rw [this, det_permute', det_submatrix_equiv_self]

variable (A a : Matrix (Fin r) (Fin r) K) (b : Matrix (Fin r) (Fin s) K) (c : Matrix (Fin s) (Fin r) K)

/-- **the pencil in adapted form** `[[A + δ a, δ b], [δ c, 0]]` -/
def pencil : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K[X] :=
  fromBlocks (A.map C + (X : K[X]) • a.map C) ((X : K[X]) • b.map C) ((X : K[X]) • c.map C) 0

/-- `𝓜 = [[A + δ a, b], [c, 0]]` -/
def mPen : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K[X] :=
  fromBlocks (A.map C + (X : K[X]) • a.map C) (b.map C) (c.map C) 0

/-- **the quadratic coefficient** `Γ = −c A⁻¹ b` -/
def gam : Matrix (Fin s) (Fin s) K := -(c * A⁻¹ * b)

/-- `diag(A, Γ)` -/
def dstar : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K := fromBlocks A 0 0 (gam A b c)

theorem pencil_eq : pencil A a b c = diagonal dvec * mPen A a b c * diagonal dvec := by
  ext (i | i) (j | j) <;>
    simp only [pencil, mPen, dvec, Matrix.diagonal_mul, Matrix.mul_diagonal, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.add_apply, Matrix.map_apply] <;> ring

theorem det_pencil_sub (K' L' : Fin q → Fin r ⊕ Fin s) :
    ((pencil A a b c).submatrix K' L').det =
      X ^ (nRight K' + nRight L') * ((mPen A a b c).submatrix K' L').det := by
  have : (pencil A a b c).submatrix K' L' =
      diagonal (fun i => dvec (K' i)) * (mPen A a b c).submatrix K' L' * diagonal (fun i => dvec (L' i)) := by
    rw [pencil_eq]; ext i j; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [this, det_mul, det_mul, det_diagonal, det_diagonal, prod_dvec, prod_dvec, pow_add]; ring

theorem eval_det_mPen (K' L' : Fin q → Fin r ⊕ Fin s) :
    ((mPen A a b c).submatrix K' L').det.eval 0 = ((fromBlocks A b c 0).submatrix K' L').det := by
  have h := RingHom.map_det (evalRingHom (0 : K)) ((mPen A a b c).submatrix K' L')
  rw [coe_evalRingHom] at h
  rw [h]
  congr 1
  ext (i) (j)
  rcases hK : K' i with i' | i' <;> rcases hL : L' j with j' | j' <;>
    simp [mPen, RingHom.mapMatrix_apply, hK, hL]

/-- the case `k = l = β`: both determinants are Schur complements -/
theorem det_balanced (hA : IsUnit A.det) (hq : q = r + β) (K' L' : Fin q → Fin r ⊕ Fin s)
    (hK : Function.Injective K') (hL : Function.Injective L') (hk : nRight K' = β) (hl : nRight L' = β) :
    ((fromBlocks A b c 0).submatrix K' L').det = ((dstar A b c).submatrix K' L').det := by
  obtain ⟨σ, K'', hσ⟩ := exists_split hq K' hK hk
  obtain ⟨τ, L'', hτ⟩ := exists_split hq L' hL hl
  have hK' : K' = Sum.map id K'' ∘ σ := funext hσ
  have hL' : L' = Sum.map id L'' ∘ τ := funext hτ
  have e1 : ∀ M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K, M.submatrix K' L' =
      (M.submatrix (Sum.map id K'') (Sum.map id L'')).submatrix σ τ := fun M => by
    rw [hK', hL']; rfl
  rw [e1, e1, det_reorder, det_reorder]
  congr 1
  let _ := invertibleOfIsUnitDet A hA
  have h1 : (fromBlocks A b c 0).submatrix (Sum.map id K'') (Sum.map id L'') =
      fromBlocks A (b.submatrix id L'') (c.submatrix K'' id) 0 := by
    ext (i | i) (j | j) <;> simp
  have h2 : (dstar A b c).submatrix (Sum.map id K'') (Sum.map id L'') =
      fromBlocks A 0 0 ((gam A b c).submatrix K'' L'') := by
    ext (i | i) (j | j) <;> simp [dstar]
  rw [h1, h2, det_fromBlocks₁₁, det_fromBlocks_zero₂₁]
  congr 2
  ext i j
  simp [gam, Matrix.mul_apply, invOf_eq_nonsing_inv]

/-- the case `k > β`: the rows in the second block lie in a space of dimension `≤ rank G ≤ β` -/
theorem det_blockdiag_zero (A' : Matrix (Fin r) (Fin r) K) (G : Matrix (Fin s) (Fin s) K) (hG : G.rank ≤ β)
    (K' L' : Fin q → Fin r ⊕ Fin s) (hk : β < nRight K') :
    ((fromBlocks A' 0 0 G).submatrix K' L').det = 0 := by
  classical
  let f : (Fin s → K) →ₗ[K] (Fin q → K) :=
    { toFun := fun w b => Sum.elim (fun _ => (0 : K)) w (L' b)
      map_add' := fun w w' => by funext b; rcases h : L' b with i | i <;> simp [h]
      map_smul' := fun t w => by funext b; rcases h : L' b with i | i <;> simp [h] }
  refine det_eq_zero_of_rows_dep _ (fun a => (K' a).isRight = true)
    ((Submodule.span K (Set.range G.row)).map f) (fun a ha => ?_) ?_
  · obtain ⟨j, hj⟩ := Sum.isRight_iff.1 ha
    refine ⟨G.row j, Submodule.subset_span ⟨j, rfl⟩, ?_⟩
    funext b
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply, hj]
    rcases h : L' b with i | i <;> simp [Matrix.row, h]
  · calc Module.finrank K ((Submodule.span K (Set.range G.row)).map f)
        ≤ Module.finrank K (Submodule.span K (Set.range G.row)) := Submodule.finrank_map_le _ _
      _ = G.rank := (Matrix.rank_eq_finrank_span_row G).symm
      _ < _ := by rw [← nRight]; omega

/-- **the leading minors in adapted form** -/
theorem lead_block (hA : IsUnit A.det) (hq : q = r + β) (hΓ : (gam A b c).rank ≤ β)
    (K' L' : Fin q → Fin r ⊕ Fin s) :
    ∃ u : K[X], ((pencil A a b c).submatrix K' L').det = X ^ (2 * β) * u ∧
      u.eval 0 = ((dstar A b c).submatrix K' L').det := by
  classical
  by_cases hK : Function.Injective K'
  swap
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, K' i = K' j ∧ i ≠ j := by
      by_contra h; push_neg at h; exact hK fun i j e => h i j e
    refine ⟨0, ?_, ?_⟩
    · rw [mul_zero]; exact det_zero_of_row_eq hne (by funext k; simp [hij])
    · rw [eval_zero]; exact (det_zero_of_row_eq hne (by funext k; simp [hij])).symm
  by_cases hL : Function.Injective L'
  swap
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, L' i = L' j ∧ i ≠ j := by
      by_contra h; push_neg at h; exact hL fun i j e => h i j e
    refine ⟨0, ?_, ?_⟩
    · rw [mul_zero]; exact det_zero_of_column_eq hne (by intro k; simp [hij])
    · rw [eval_zero]; exact (det_zero_of_column_eq hne (by intro k; simp [hij])).symm
  have hk := nRight_ge hq K' hK
  have hl := nRight_ge hq L' hL
  rcases eq_or_lt_of_le hk with hk' | hk'
  · rcases eq_or_lt_of_le hl with hl' | hl'
    · refine ⟨((mPen A a b c).submatrix K' L').det, ?_, ?_⟩
      · rw [det_pencil_sub, ← hk', ← hl', two_mul]
      · rw [eval_det_mPen, det_balanced A b c hA hq K' L' hK hL hk'.symm hl'.symm]
    · refine ⟨X ^ (nRight K' + nRight L' - 2 * β) * ((mPen A a b c).submatrix K' L').det, ?_, ?_⟩
      · rw [det_pencil_sub, ← mul_assoc, ← pow_add]; congr 2; omega
      · rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
        -- columns: transpose
        have := det_blockdiag_zero (β := β) Aᵀ (gam A b c)ᵀ (by rw [Matrix.rank_transpose]; exact hΓ)
          L' K' hl'
        rw [← det_transpose, ← this]
        congr 1
        ext i j
        rcases hi : L' i with i' | i' <;> rcases hj : K' j with j' | j' <;> simp [dstar, hi, hj]
  · refine ⟨X ^ (nRight K' + nRight L' - 2 * β) * ((mPen A a b c).submatrix K' L').det, ?_, ?_⟩
    · rw [det_pencil_sub, ← mul_assoc, ← pow_add]; congr 2; omega
    · rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
      exact (det_blockdiag_zero A (gam A b c) hΓ K' L' hk').symm

end Claim4
