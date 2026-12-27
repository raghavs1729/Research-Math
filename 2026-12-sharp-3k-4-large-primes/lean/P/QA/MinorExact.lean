import P.QA.MinorCoeff
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# QA/MinorExact — `lem:leadminor`, exact form for all compressions

`coeff_minor_eq`: over a field, with `ℒ(δ) = [[0, δβ], [δγ, A + δa]]` (`QA.Lbl`), `q = |Y| + s`, `A t = γ` and
`rk(β t) ≤ s`, the coefficient of `δ^{2s}` in `det (Uᵀ ℒ(δ) W)` is `det (Uᵀ ℒ_* W)` for **all** `U, W`, with
`ℒ_* = diag(−β t, A)` (the source's `G^t diag(A₀ ⊗ I, Γ) G` in adapted coordinates; `Γ = −β A⁻¹ γ`).
Proof: termwise in the Cauchy–Binet expansion (`QA.det_expand`); a minor of a block-diagonal matrix with `s_f` rows
and `s_g` columns in the first block vanishes unless `s_f = s_g ≤` the rank of the first block (`minor_blockDiag`).
-/

open Matrix Polynomial

noncomputable section

namespace QA

section blockDiag

variable {F : Type*} [Field F] {R' Y' : Type*} [Fintype R'] [DecidableEq R'] [Fintype Y'] [DecidableEq Y'] {q : ℕ}

/-- the number of indices of the first block -/
def nL (f : Fin q → R' ⊕ Y') : ℕ := (Finset.univ.filter fun i => (f i).isLeft).card

theorem minor_blockDiag_le (G : Matrix R' R' F) (A' : Matrix Y' Y' F) (f g : Fin q → R' ⊕ Y')
    (h : ((fromBlocks G 0 0 A').submatrix f g).det ≠ 0) : nL f ≤ nL g ∧ nL f ≤ G.rank := by
  classical
  set M := (fromBlocks G 0 0 A').submatrix f g
  set S := {i : Fin q // (f i).isLeft}
  set T := {j : Fin q // (g j).isLeft}
  have hS : Fintype.card S = nL f := Fintype.card_subtype _
  have hT : Fintype.card T = nL g := Fintype.card_subtype _
  set r : S → R' := fun i => (f i.1).getLeft i.2
  set c : T → R' := fun j => (g j.1).getLeft j.2
  set G' : Matrix S T F := G.submatrix r c
  have hfr : ∀ i : S, f i.1 = Sum.inl (r i) := fun i => (Sum.inl_getLeft _ i.2).symm
  have hgc : ∀ j : T, g j.1 = Sum.inl (c j) := fun j => (Sum.inl_getLeft _ j.2).symm
  -- extension by zero
  let ext : (T → F) →ₗ[F] (Fin q → F) :=
    { toFun := fun v j => if hj : (g j).isLeft then v ⟨j, hj⟩ else 0
      map_add' := fun v w => by funext j; by_cases hj : (g j).isLeft <;> simp [hj]
      map_smul' := fun a v => by funext j; by_cases hj : (g j).isLeft <;> simp [hj] }
  have hrow : ∀ i : S, ext (G' i) = M i.1 := fun i => by
    funext j
    simp only [ext, LinearMap.coe_mk, AddHom.coe_mk, M, submatrix_apply, hfr i]
    split_ifs with hj
    · rw [hgc ⟨j, hj⟩]; rfl
    · rcases hg : g j with a | y
      · rw [hg] at hj; simp at hj
      · rfl
  have hli : LinearIndependent F fun i : S => M i.1 :=
    (linearIndependent_rows_of_det_ne_zero h).comp _ Subtype.val_injective
  have hli' : LinearIndependent F G' := by
    refine LinearIndependent.of_comp ext ?_
    convert hli using 1
    funext i; exact hrow i
  have hrk : G'.rank = Fintype.card S := by
    rw [rank_eq_finrank_span_row]; exact finrank_span_eq_card hli'
  refine ⟨?_, ?_⟩
  · rw [← hS, ← hT, ← hrk]; exact rank_le_card_width G'
  · rw [← hS, ← hrk]; exact rank_submatrix_le G r c

theorem det_submatrix_equiv_eq {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e e' : n ≃ m) (M : Matrix m m R) :
    (M.submatrix e e').det = ((Equiv.Perm.sign (e'.trans e.symm) : ℤ) : R) * M.det := by
  have h1 : M.submatrix e e' = (M.submatrix e e).submatrix id (e'.trans e.symm) := by
    ext i j; simp
  rw [h1, det_permute', det_submatrix_equiv_self]

theorem rank_neg' {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n F) : (-M).rank = M.rank := by
  rw [← neg_one_smul F M, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]

theorem minor_coeff_eq {s : ℕ} (hq : q = Fintype.card Y' + s) (β : Matrix R' Y' F) (γ : Matrix Y' R' F)
    (A a : Matrix Y' Y' F) (t : Matrix Y' R' F) (ht : A * t = γ) (hrk : (β * t).rank ≤ s)
    (f g : Fin q → R' ⊕ Y') :
    ((Lbl β γ A a).submatrix f g).det.coeff (2 * s) = ((fromBlocks (-(β * t)) 0 0 A).submatrix f g).det := by
  classical
  by_cases hf : Function.Injective f
  swap
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hf
      obtain ⟨i, j, h, h'⟩ := hf; exact ⟨i, j, h, h'⟩
    rw [det_zero_of_row_eq hne (by funext k; simp [hij]), det_zero_of_row_eq hne (by funext k; simp [hij])]
    simp
  by_cases hg : Function.Injective g
  swap
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, g i = g j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hg
      obtain ⟨i, j, h, h'⟩ := hg; exact ⟨i, j, h, h'⟩
    rw [det_zero_of_column_eq hne (by intro k; simp [hij]), det_zero_of_column_eq hne (by intro k; simp [hij])]
    simp
  have hcount : ∀ f : Fin q → R' ⊕ Y', Function.Injective f → s ≤ nL f := by
    intro f hf
    have h1 : (Finset.univ.filter fun i => ¬ (f i).isLeft).card ≤ Fintype.card Y' := by
      rw [← Finset.card_univ, ← Finset.card_map (Function.Embedding.inr (α := R') (β := Y')),
        ← Finset.card_map ⟨f, hf⟩]
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rcases h : f i with a | y
      · rw [h] at hi; simp at hi
      · simp
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) fun i => ((f i).isLeft : Prop)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    unfold nL
    omega
  have hprod : ∀ f : Fin q → R' ⊕ Y', ∏ i, (wt (f i) : F[X]) = X ^ nL f := by
    intro f
    simp only [wt, nL]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hdet : ((Lbl β γ A a).submatrix f g).det = X ^ nL f * (X ^ nL g * ((Nbl β γ A a).submatrix f g).det) := by
    have e : (Lbl β γ A a).submatrix f g = Matrix.of fun i j => wt (f i) *
        (Matrix.of fun i j => wt (g j) * (Nbl β γ A a).submatrix f g i j) i j := by
      ext1 i j
      simp only [of_apply, submatrix_apply, Lbl_apply]; ring
    rw [e, det_mul_column, det_mul_row, hprod, hprod]
  have c1 := hcount f hf
  have c2 := hcount g hg
  rw [hdet, ← mul_assoc, ← pow_add, coeff_X_pow_mul']
  split_ifs with hle
  · have c3 : 2 * s - (nL f + nL g) = 0 := by omega
    rw [c3, coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
    have h0 : (evalRingHom (0 : F)).mapMatrix ((Nbl β γ A a).submatrix f g) = (fromBlocks 0 β γ A).submatrix f g := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, submatrix_apply, Nbl]
      rcases f i with x | x <;> rcases g j with y | y <;> simp
    rw [h0]
    have hf' : nL f = s := by omega
    have hg' : nL g = s := by omega
    obtain ⟨e, r, he⟩ := exists_sort f hf hq hf'
    obtain ⟨e', c, he'⟩ := exists_sort g hg hq hg'
    have hs : ((Equiv.Perm.sign (e'.trans e.symm) : ℤ) : F) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (e'.trans e.symm)) with h | h <;> rw [h] <;> simp
    refine mul_left_cancel₀ hs ?_
    rw [← det_submatrix_equiv_eq, ← det_submatrix_equiv_eq]
    have h3 : ∀ N : Matrix (R' ⊕ Y') (R' ⊕ Y') F, (N.submatrix f g).submatrix e e' =
        N.submatrix (Sum.map r id) (Sum.map c id) := fun N => by
      ext i j; simp only [submatrix_apply, he, he']
    rw [h3, h3, det_block_t β γ A t ht]
    have h4 : (fromBlocks (-(β * t)) 0 0 A).submatrix (Sum.map r id) (Sum.map c id) =
        fromBlocks (-((β * t).submatrix r c)) 0 0 A := by
      ext x y; rcases x with x | x <;> rcases y with y | y <;> rfl
    rw [h4, det_fromBlocks_zero₂₁]
  · by_contra hne
    have k1 := minor_blockDiag_le (-(β * t)) A f g (Ne.symm hne)
    have htr : ((fromBlocks (-(β * t)) 0 0 A).submatrix f g)ᵀ =
        (fromBlocks (-(β * t))ᵀ 0 0 Aᵀ).submatrix g f := by
      ext i j; simp only [transpose_apply, submatrix_apply]
      rcases f j with x | x <;> rcases g i with y | y <;> rfl
    have k2 := minor_blockDiag_le (-(β * t))ᵀ Aᵀ g f (by rw [← htr, det_transpose]; exact Ne.symm hne)
    rw [rank_transpose, rank_neg'] at k2
    rw [rank_neg'] at k1
    omega

/-- **`lem:leadminor`, exact form**: the `δ^{2s}` coefficient of every compressed minor -/
theorem coeff_minor_eq {s : ℕ} (hq : q = Fintype.card Y' + s) (β : Matrix R' Y' F) (γ : Matrix Y' R' F)
    (A a : Matrix Y' Y' F) (t : Matrix Y' R' F) (ht : A * t = γ) (hrk : (β * t).rank ≤ s)
    (U W : Matrix (R' ⊕ Y') (Fin q) F) :
    ((U.map C)ᵀ * Lbl β γ A a * W.map C).det.coeff (2 * s) = (Uᵀ * fromBlocks (-(β * t)) 0 0 A * W).det := by
  rw [det_expand, finsetSum_coeff, det_expand]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e1 : ∏ i, (U.map C) (f i) i = C (∏ i, U (f i) i) := by simp [map_prod]
  have e2 : ∏ i, (W.map C) (g i) i = C (∏ i, W (g i) i) := by simp [map_prod]
  rw [e1, e2, coeff_C_mul, coeff_C_mul, minor_coeff_eq hq β γ A a t ht hrk f g]

end blockDiag

end QA
