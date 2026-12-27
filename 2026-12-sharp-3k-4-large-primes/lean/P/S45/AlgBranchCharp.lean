import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# S45/AlgBranchCharp — a divisor of the characteristic polynomial from `ω B = N` (library)

`ω`, `N` skew matrices over a field, `ω B = N`, `J` a principal index set with `|J| = rank ω`, `det ω_J ≠ 0`. Then `B`
preserves `ker ω`, the induced map on `k^n / ker ω ≅ k^J` has the matrix `C = N_J ω_J⁻¹`, and `χ(C) ∣ χ(B)`
(`charpoly_dvd`). Used with `ω = ι_x τ`, `N = ι_Y τ`, `B = dY` (w2-a6.tex, Lemma `w2-inker`, last part).
-/

open Matrix Module

namespace S3.O15.AlgB

variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]

/-- the kernel of the rows `J` is the kernel of `ω` -/
theorem ker_rows {ω : Matrix n n k} (J : Finset n) (hJ : J.card = ω.rank)
    (hdet : (ω.submatrix (Subtype.val : J → n) (Subtype.val : J → n)).det ≠ 0) {v : n → k}
    (hv : ω.submatrix (Subtype.val : J → n) id *ᵥ v = 0) : ω *ᵥ v = 0 := by
  set R := ω.submatrix (Subtype.val : J → n) id
  have hle : LinearMap.ker ω.mulVecLin ≤ LinearMap.ker R.mulVecLin := fun w hw => by
    rw [LinearMap.mem_ker, mulVecLin_apply] at hw ⊢
    funext i
    exact congrFun hw i.1
  have hR : ω.rank ≤ R.rank := by
    have h1 : (ω.submatrix (Subtype.val : J → n) (Subtype.val : J → n)).rank = J.card := by
      rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)), Fintype.card_coe]
    have h2 : ω.submatrix (Subtype.val : J → n) (Subtype.val : J → n) = R * (1 : Matrix n n k).submatrix id (Subtype.val : J → n) := by
      ext i j; simp [R, Matrix.mul_apply, Matrix.one_apply]
    rw [← hJ, ← h1, h2]
    exact rank_mul_le_left _ _
  have h1 := LinearMap.finrank_range_add_finrank_ker ω.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  have h3 : finrank k (LinearMap.ker R.mulVecLin) ≤ finrank k (LinearMap.ker ω.mulVecLin) := by
    have e1 : finrank k (LinearMap.range ω.mulVecLin) = ω.rank := finrank_range_mulVecLin _
    have e2 : finrank k (LinearMap.range R.mulVecLin) = R.rank := finrank_range_mulVecLin _
    omega
  have h4 := Submodule.eq_of_le_of_finrank_le hle h3
  have : v ∈ LinearMap.ker R.mulVecLin := hv
  rw [← h4] at this
  exact this

/-- the rows `J` intertwine `B` with `C = N_J ω_J⁻¹` -/
theorem rows_intertwine {ω B N : Matrix n n k} (hω : ωᵀ = -ω) (hN : Nᵀ = -N) (h : ω * B = N) (J : Finset n)
    (hJ : J.card = ω.rank) (hdet : (ω.submatrix (Subtype.val : J → n) (Subtype.val : J → n)).det ≠ 0) :
    ω.submatrix (Subtype.val : J → n) id * B =
      (N.submatrix (Subtype.val : J → n) (Subtype.val : J → n) * (ω.submatrix (Subtype.val : J → n) (Subtype.val : J → n))⁻¹) *
        ω.submatrix (Subtype.val : J → n) id := by
  set ωJ := ω.submatrix (Subtype.val : J → n) (Subtype.val : J → n)
  set R := ω.submatrix (Subtype.val : J → n) id
  set I : Matrix n J k := (1 : Matrix n n k).submatrix id Subtype.val
  have hu : IsUnit ωJ.det := isUnit_iff_ne_zero.2 hdet
  have hRI : R * I = ωJ := by ext i j; simp [R, I, ωJ, Matrix.mul_apply, Matrix.one_apply]
  set Z : Matrix n n k := 1 - I * ωJ⁻¹ * R
  have hRZ : R * Z = 0 := by
    simp only [Z, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hRI, mul_nonsing_inv _ hu, Matrix.one_mul,
      sub_self]
  have hωZ : ω * Z = 0 := by
    refine ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, Matrix.zero_mulVec]
    refine ker_rows J hJ hdet ?_
    rw [mulVec_mulVec]
    change (R * Z) *ᵥ _ = 0
    rw [hRZ, Matrix.zero_mulVec]
  have hNZ : N * Z = 0 := by
    have h1 : N = Bᵀ * ω := by
      have h2 := congrArg Matrix.transpose h
      rw [transpose_mul, hω, hN, Matrix.mul_neg, neg_inj] at h2
      exact h2.symm
    rw [h1, Matrix.mul_assoc, hωZ, Matrix.mul_zero]
  have h3 : N = N * I * ωJ⁻¹ * R := by
    have h4 : N * Z = N - N * I * ωJ⁻¹ * R := by
      simp only [Z, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [h4] at hNZ
    exact sub_eq_zero.1 hNZ
  have h5 : R * B = N.submatrix (Subtype.val : J → n) id := by
    rw [← h]; ext i j; simp [R, Matrix.mul_apply]
  have h6 : N.submatrix (Subtype.val : J → n) (Subtype.val : J → n) = N.submatrix (Subtype.val : J → n) id * I := by
    ext i j; simp [I, Matrix.mul_apply, Matrix.one_apply]
  have h7 : N.submatrix (Subtype.val : J → n) id = N.submatrix (Subtype.val : J → n) id * (I * ωJ⁻¹ * R) := by
    ext i j
    have h8 := congrFun (congrFun h3 i.1) j
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc I] at h8
    exact h8
  rw [h5, h6]
  conv_lhs => rw [h7]
  simp only [Matrix.mul_assoc]

/-- **`χ(N_J ω_J⁻¹) ∣ χ(B)`** -/
theorem charpoly_dvd {ω B N : Matrix n n k} (hω : ωᵀ = -ω) (hN : Nᵀ = -N) (h : ω * B = N) (J : Finset n)
    (hJ : J.card = ω.rank) (hdet : (ω.submatrix (Subtype.val : J → n) (Subtype.val : J → n)).det ≠ 0) :
    (N.submatrix (Subtype.val : J → n) (Subtype.val : J → n) *
      (ω.submatrix (Subtype.val : J → n) (Subtype.val : J → n))⁻¹).charpoly ∣ B.charpoly := by
  classical
  have hint := rows_intertwine hω hN h J hJ hdet
  set ωJ := ω.submatrix (Subtype.val : J → n) (Subtype.val : J → n)
  set R := ω.submatrix (Subtype.val : J → n) id
  set Cm := N.submatrix (Subtype.val : J → n) (Subtype.val : J → n) * ωJ⁻¹
  let e : J ⊕ {a // a ∉ J} ≃ n := Equiv.sumCompl (· ∈ J)
  let B' : Matrix (J ⊕ {a // a ∉ J}) (J ⊕ {a // a ∉ J}) k := B.submatrix e e
  let W : Matrix J {a // a ∉ J} k := ω.submatrix Subtype.val Subtype.val
  let P : Matrix (J ⊕ {a // a ∉ J}) (J ⊕ {a // a ∉ J}) k := fromBlocks ωJ W 0 1
  have hP : IsUnit P.det := by
    rw [det_fromBlocks_zero₂₁, det_one, mul_one]; exact isUnit_iff_ne_zero.2 hdet
  have hrow : ∀ (i : J) (j), P (Sum.inl i) j = R i (e j) := by rintro i (j | j) <;> rfl
  let A' := P * B' * P⁻¹
  have hAP : A' * P = P * B' := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hP, Matrix.mul_one]
  have h1 : ∀ (i : J) (j), (P * B') (Sum.inl i) j = ∑ l : J, Cm i l * P (Sum.inl l) j := fun i j => by
    have h2 : (P * B') (Sum.inl i) j = (R * B) i (e j) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
      exact Finset.sum_congr rfl fun a _ => by rw [hrow]; rfl
    rw [h2, hint, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [hrow]
  let F : Matrix (J ⊕ {a // a ∉ J}) (J ⊕ {a // a ∉ J}) k := fromBlocks Cm 0 0 1
  have h3 : ∀ (i : J) (j), A' (Sum.inl i) j = F (Sum.inl i) j := fun i j => by
    have h4 : ∀ l, (P * B') (Sum.inl i) l = (F * P : Matrix _ _ k) (Sum.inl i) l := fun l => by
      rw [h1, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [F]
    have h5 : A' (Sum.inl i) j = (F * P * P⁻¹ : Matrix _ _ k) (Sum.inl i) j := by
      simp only [A']
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [h4]
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hP, Matrix.mul_one] at h5
    exact h5
  have h6 : A' = fromBlocks Cm 0 A'.toBlocks₂₁ A'.toBlocks₂₂ := by
    ext (i | i) j
    · rw [h3]; rcases j with j | j <;> rfl
    · rcases j with j | j <;> rfl
  have h7 : B.charpoly = A'.charpoly := by
    have h8 := C_det_mul_charpoly_of_mul_eq_mul hAP
    have h9 : B'.charpoly = B.charpoly := charpoly_reindex e.symm B
    rw [← h9]
    exact (mul_left_cancel₀ (Polynomial.C_ne_zero.2 hP.ne_zero) h8).symm
  rw [h7, h6, charpoly_fromBlocks_zero₁₂]
  exact dvd_mul_right _ _

/-- the values of `χ(N_J ω_J⁻¹)` -/
theorem det_mul_eval_charpoly {m : Type*} [Fintype m] [DecidableEq m] {ωJ NJ : Matrix m m k} (hdet : ωJ.det ≠ 0)
    (c : k) : ωJ.det * (NJ * ωJ⁻¹).charpoly.eval c = (c • ωJ - NJ).det := by
  have h : (scalar m c - NJ * ωJ⁻¹) * ωJ = c • ωJ - NJ := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.mul_one,
      scalar_apply, ← smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul]
  rw [eval_charpoly, ← h, det_mul, mul_comm]

end S3.O15.AlgB
