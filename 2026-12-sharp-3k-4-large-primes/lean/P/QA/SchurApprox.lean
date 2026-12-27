import P.QA.SchurTensor
import P.QA.CabSecond
import Mathlib.RingTheory.Localization.FractionRing

/-!
# QA/SchurApprox — from approximate to exact adapted blocks (`lem:w3-pole`, block elimination)

Over `O = L⟦X⟧`: a skew matrix `G₀` and skew directions `N_α` of a family of rank at most `|Y|`, a basis `P = [P_R | P_W | P_U]`
of `O^n` in which `G₀` is `diag(0, X Ω, J)` modulo `X³`. The radical is corrected to `P_R − P_Y Z` with `Z = O(X²)` on `W`
and `O(X³)` on `U`, and the second forms are read off, modulo `X³`, from approximate solutions `t_α` of
`G₀ t_α = N_α P_R` (`coeff_approx_dvd`).
-/

open Matrix Polynomial

open scoped Kronecker PowerSeries

noncomputable section

namespace QA

open Fuchs (Ax)

section sol

variable {L : Type*} [Field L] {R Wt Ut : Type*} [Fintype Wt] [DecidableEq Wt] [Fintype Ut] [DecidableEq Ut]

theorem isUnit_det_of_const {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n L⟦X⟧}
    (h : PowerSeries.constantCoeff M.det ≠ 0) : IsUnit M.det :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

/-- the hypotheses on the block `A` on `W ⊕ U` -/
structure ABlk (A : Matrix (Wt ⊕ Ut) (Wt ⊕ Ut) L⟦X⟧) (Ω : Matrix Wt Wt L⟦X⟧) : Prop where
  WW : ∀ w w', A (Sum.inl w) (Sum.inl w') = (PowerSeries.X : L⟦X⟧) * Ω w w'
  hΩ : PowerSeries.constantCoeff Ω.det ≠ 0
  WU : ∀ w u, (PowerSeries.X : L⟦X⟧) ^ 3 ∣ A (Sum.inl w) (Sum.inr u)
  UW : ∀ u w, (PowerSeries.X : L⟦X⟧) ^ 3 ∣ A (Sum.inr u) (Sum.inl w)
  hJ : PowerSeries.constantCoeff (A.toBlocks₂₂).det ≠ 0

variable {A : Matrix (Wt ⊕ Ut) (Wt ⊕ Ut) L⟦X⟧} {Ω : Matrix Wt Wt L⟦X⟧}

/-- `A = diag(X, 1) A°` with `A°` invertible -/
theorem ABlk.factor (h : ABlk A Ω) : ∃ A₀ : Matrix (Wt ⊕ Ut) (Wt ⊕ Ut) L⟦X⟧, IsUnit A₀.det ∧
    (∀ i j, A i j = (if i.isLeft then PowerSeries.X else 1) * A₀ i j) := by
  choose e he using h.WU
  choose f hf using h.UW
  refine ⟨fromBlocks Ω (Matrix.of fun w u => PowerSeries.X ^ 2 * e w u) (Matrix.of fun u w => PowerSeries.X ^ 3 * f u w)
    A.toBlocks₂₂, isUnit_det_of_const ?_, fun i j => ?_⟩
  · rw [RingHom.map_det]
    have : (PowerSeries.constantCoeff (R := L)).mapMatrix (fromBlocks Ω (Matrix.of fun w u => PowerSeries.X ^ 2 * e w u)
        (Matrix.of fun u w => PowerSeries.X ^ 3 * f u w) A.toBlocks₂₂) =
        fromBlocks ((PowerSeries.constantCoeff (R := L)).mapMatrix Ω) 0 0 ((PowerSeries.constantCoeff (R := L)).mapMatrix A.toBlocks₂₂) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp
    rw [this, det_fromBlocks_zero₂₁, ← RingHom.map_det, ← RingHom.map_det]
    exact mul_ne_zero h.hΩ h.hJ
  · rcases i with i | i <;> rcases j with j | j
    · simp [h.WW]
    · simp only [he, Sum.isLeft_inl, if_true, fromBlocks_apply₁₂, of_apply]; ring
    · simp [hf]
    · simp [toBlocks₂₂]

theorem ABlk.X_pow_dvd (h : ABlk A Ω) : (PowerSeries.X : L⟦X⟧) ^ Fintype.card Wt ∣ A.det := by
  obtain ⟨A₀, -, h1⟩ := h.factor
  have : A = Matrix.of fun i j => (if i.isLeft then PowerSeries.X else 1) * A₀ i j := by ext1 i j; exact h1 i j
  rw [this, det_mul_column]
  refine Dvd.dvd.mul_right ?_ _
  rw [Fintype.prod_sum_type]; simp

theorem ABlk.det_ne_zero (h : ABlk A Ω) : A.det ≠ 0 := by
  obtain ⟨A₀, hu, h1⟩ := h.factor
  have : A = Matrix.of fun i j => (if i.isLeft then PowerSeries.X else 1) * A₀ i j := by ext1 i j; exact h1 i j
  rw [this, det_mul_column]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) hu.ne_zero
  split_ifs
  · exact PowerSeries.X_ne_zero
  · exact one_ne_zero

/-- solving `A y = O(X³)` -/
theorem ABlk.solve (h : ABlk A Ω) (g : Matrix (Wt ⊕ Ut) R L⟦X⟧) (hg : ∀ i r, (PowerSeries.X : L⟦X⟧) ^ 3 ∣ g i r) :
    ∃ y : Matrix (Wt ⊕ Ut) R L⟦X⟧, A * y = g ∧ (∀ w r, (PowerSeries.X : L⟦X⟧) ^ 2 ∣ y (Sum.inl w) r) ∧
      ∀ u r, (PowerSeries.X : L⟦X⟧) ^ 3 ∣ y (Sum.inr u) r := by
  obtain ⟨A₀, hu, h1⟩ := h.factor
  choose g₀ hg₀ using hg
  set g' : Matrix (Wt ⊕ Ut) R L⟦X⟧ := Matrix.of fun i r =>
    (if i.isLeft then PowerSeries.X ^ 2 else PowerSeries.X ^ 3) * g₀ i r
  have hy2 : A₀ * (A₀⁻¹ * g') = g' := mul_nonsing_inv_cancel_left _ _ hu
  have hall : ∀ i r, (PowerSeries.X : L⟦X⟧) ^ 2 ∣ (A₀⁻¹ * g') i r := fun i r => by
    rw [Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_left ?_ _
    simp only [g', of_apply]
    split_ifs
    · exact dvd_mul_right _ _
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by norm_num)) _
  refine ⟨A₀⁻¹ * g', ?_, fun w r => hall _ r, fun u r => ?_⟩
  · ext1 i r
    have h2 := congrFun (congrFun hy2 i) r
    rw [Matrix.mul_apply] at h2 ⊢
    simp only [h1, mul_assoc]
    rw [← Finset.mul_sum, h2, hg₀]
    simp only [g', of_apply]
    split_ifs <;> ring
  · -- the `U`-rows
    set y := A₀⁻¹ * g'
    have h3 : A.toBlocks₂₂ * (Matrix.of fun u r => y (Sum.inr u) r) =
        Matrix.of fun u r => g (Sum.inr u) r - ∑ w, A (Sum.inr u) (Sum.inl w) * y (Sum.inl w) r := by
      ext1 u r
      have h4 : (A * y) (Sum.inr u) r = g (Sum.inr u) r := by
        have h2 := congrFun (congrFun hy2 (Sum.inr u)) r
        rw [Matrix.mul_apply] at h2 ⊢
        simp only [h1, mul_assoc]
        rw [← Finset.mul_sum, h2, hg₀]
        simp [g']
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at h4
      rw [of_apply, ← h4, add_sub_cancel_left, Matrix.mul_apply]
      rfl
    have hJu := isUnit_det_of_const h.hJ
    have h5 : (Matrix.of fun u r => y (Sum.inr u) r) = (A.toBlocks₂₂)⁻¹ *
        Matrix.of fun u r => g (Sum.inr u) r - ∑ w, A (Sum.inr u) (Sum.inl w) * y (Sum.inl w) r := by
      rw [← h3, nonsing_inv_mul_cancel_left _ _ hJu]
    have h6 := congrFun (congrFun h5 u) r
    rw [of_apply] at h6
    rw [h6, Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_left ?_ _
    rw [of_apply]
    refine dvd_sub (hg₀ _ _ ▸ dvd_mul_right _ _) (Finset.dvd_sum fun w _ => Dvd.dvd.mul_right (h.UW k w) _)

end sol

/-- exact facts at the corrected radical: the directions vanish on it and the forms `β_α t_β` are antisymmetric -/
theorem exact_facts {O K₀ n R Y : Type*} [CommRing O] [Field K₀] [Infinite K₀] [Algebra O K₀]
    (hinj : Function.Injective (algebraMap O K₀)) [Fintype n] [DecidableEq n] [Fintype R] [DecidableEq R] [Fintype Y]
    [DecidableEq Y] (G₀ N N' : Matrix n n O) (Pr : Matrix n R O) (PY : Matrix n Y O)
    (hA : (PYᵀ * G₀ * PY).det ≠ 0) (hL : Prᵀ * G₀ * PY = 0) (hR : PYᵀ * G₀ * Pr = 0)
    (hrk : ∀ M ∈ ({N, N', N + N'} : Set (Matrix n n O)), ∀ ε : K₀,
      (G₀.map (algebraMap O K₀) + ε • M.map (algebraMap O K₀)).rank ≤ Fintype.card Y)
    (t t' : Matrix Y R O) (ht : (PYᵀ * G₀ * PY) * t = PYᵀ * N * Pr) (ht' : (PYᵀ * G₀ * PY) * t' = PYᵀ * N' * Pr) :
    Prᵀ * N * Pr = 0 ∧ Prᵀ * N * PY * t' = -(Prᵀ * N' * PY * t) := by
  classical
  set φ := algebraMap O K₀
  let e : Fin (Fintype.card Y) ≃ Y := (Fintype.equivFin Y).symm
  set U₁ : Matrix n (Fin (Fintype.card Y)) K₀ := (PY.map φ).submatrix id e
  set M₀ := G₀.map φ
  have hAφ : U₁ᵀ * M₀ * U₁ = ((PYᵀ * G₀ * PY).map φ).submatrix e e := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map]; rfl
  have hAu : IsUnit (U₁ᵀ * M₀ * U₁).det := by
    rw [hAφ, det_submatrix_equiv_self, isUnit_iff_ne_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h => hA (hinj (by rw [h, map_zero]))
  have hr0 : M₀.rank ≤ Fintype.card Y := by
    have := hrk N (by simp) 0
    simpa using this
  have hg := ginv_eq M₀ U₁ U₁ hAu hr0
  have hLφ : (Pr.map φ)ᵀ * M₀ * U₁ = 0 := by
    have := congrArg (fun M => (M.map φ).submatrix id e) hL
    simp only [Matrix.map_mul, transpose_map] at this
    rw [show (Pr.map φ)ᵀ * M₀ * U₁ = ((Pr.map φ)ᵀ * M₀ * PY.map φ).submatrix id e from rfl, this]
    ext i j; simp
  have hRφ : U₁ᵀ * M₀ * Pr.map φ = 0 := by
    have := congrArg (fun M => (M.map φ).submatrix e id) hR
    simp only [Matrix.map_mul, transpose_map] at this
    rw [show U₁ᵀ * M₀ * Pr.map φ = ((PY.map φ)ᵀ * M₀ * Pr.map φ).submatrix e id from rfl, this]
    ext i j; simp
  have hL0 : (Pr.map φ)ᵀ * M₀ = 0 := by
    calc (Pr.map φ)ᵀ * M₀ = (Pr.map φ)ᵀ * (M₀ * U₁ * (U₁ᵀ * M₀ * U₁)⁻¹ * (U₁ᵀ * M₀)) := by rw [hg]
      _ = ((Pr.map φ)ᵀ * M₀ * U₁) * ((U₁ᵀ * M₀ * U₁)⁻¹ * (U₁ᵀ * M₀)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hLφ, Matrix.zero_mul]
  have hR0 : M₀ * Pr.map φ = 0 := by
    calc M₀ * Pr.map φ = (M₀ * U₁ * (U₁ᵀ * M₀ * U₁)⁻¹ * (U₁ᵀ * M₀)) * Pr.map φ := by rw [hg]
      _ = (M₀ * U₁ * (U₁ᵀ * M₀ * U₁)⁻¹) * (U₁ᵀ * M₀ * Pr.map φ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hRφ, Matrix.mul_zero]
  have hu : ∀ r, (fun k => φ (Pr k r)) ᵥ* M₀ = 0 := fun r => by
    funext q; exact congrFun (congrFun hL0 r) q
  have hv : ∀ r, M₀ *ᵥ (fun k => φ (Pr k r)) = 0 := fun r => by
    funext q; exact congrFun (congrFun hR0 q) r
  have hrk' : ∀ M : Matrix n n K₀, M ∈ ({N.map φ, N'.map φ, N.map φ + N'.map φ} : Set _) →
      ∀ ε : K₀, (M₀ + ε • M).rank ≤ Fintype.card Y := by
    rintro M (rfl | rfl | rfl) ε
    · exact hrk N (by simp) ε
    · exact hrk N' (by simp) ε
    · have := hrk (N + N') (by simp) ε
      rwa [Matrix.map_add _ (map_add φ)] at this
  constructor
  · ext r r'
    apply hinj
    have := schur_a M₀ (N.map φ) U₁ U₁ hAu (hrk' _ (by simp)) (hu r) (hv r')
    rw [Matrix.zero_apply, map_zero, ← this]
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, map_sum, map_mul, Matrix.map_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · -- the form through `t`
    have hC : ∀ (M M' : Matrix n n O) (s : Matrix Y R O), (PYᵀ * G₀ * PY) * s = PYᵀ * M' * Pr → ∀ r r',
        φ ((Prᵀ * M * PY * s) r r') = Bpr M₀ (M.map φ) (M'.map φ) U₁ U₁ (fun k => φ (Pr k r)) fun k => φ (Pr k r') := by
      intro M M' s hs r r'
      have h1 : (U₁ᵀ * M₀ * U₁) * (s.map φ).submatrix e id = U₁ᵀ * M'.map φ * Pr.map φ := by
        rw [hAφ, submatrix_mul_equiv, ← Matrix.map_mul, hs, Matrix.map_mul, Matrix.map_mul, transpose_map]; rfl
      have h2 : (s.map φ).submatrix e id = (U₁ᵀ * M₀ * U₁)⁻¹ * (U₁ᵀ * M'.map φ * Pr.map φ) := by
        rw [← h1, nonsing_inv_mul_cancel_left _ _ hAu]
      have h3 : (Prᵀ * M * PY * s).map φ = (Pr.map φ)ᵀ * M.map φ * U₁ * (U₁ᵀ * M₀ * U₁)⁻¹ *
          (U₁ᵀ * M'.map φ * Pr.map φ) := by
        rw [Matrix.mul_assoc _ (U₁ᵀ * M₀ * U₁)⁻¹, ← h2, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, transpose_map]
        ext i j
        simp only [Matrix.mul_apply, submatrix_apply, id]
        rw [← Equiv.sum_comp e]
        rfl
      have h4 := congrFun (congrFun h3 r) r'
      rw [Matrix.map_apply] at h4
      rw [h4, Bpr]
      simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.map_apply]
    ext r r'
    apply hinj
    rw [Matrix.neg_apply, map_neg, hC N N' t' ht' r r', hC N' N t ht r r']
    exact schur_b_antisymm M₀ (N.map φ) (N'.map φ) U₁ U₁ hAu hrk' (hu r) (hv r')

end QA
