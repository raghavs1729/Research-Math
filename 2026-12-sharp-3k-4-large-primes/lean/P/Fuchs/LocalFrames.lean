import P.Fuchs.Frame
import P.Fuchs.SolFrame
import P.Fuchs.Frobenius

/-!
# Local Frobenius frames of system (3) at `0`, `∞`, `1`

Linear algebra of the leading matrices (`H₀` upper triangular with diagonal `x`, `H₀ + B` lower
triangular with diagonal `y`, `B = w uᵀ` with eigenvalues `a` and `0`), Frobenius solutions with a
prescribed invertible initial matrix, and Lipschitz bounds near the base point.
-/

open Matrix Metric Set

noncomputable section

namespace Fuchs

variable {n : ℕ}

/-- an eigenvector of an upper triangular matrix with injective diagonal, supported below `α` -/
theorem exists_eigvec_upper {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.BlockTriangular id)
    (hd : Function.Injective fun i => M i i) (α : Fin n) :
    ∃ v : Fin n → ℂ, v α = 1 ∧ (∀ i, α < i → v i = 0) ∧ M *ᵥ v = M α α • v := by
  classical
  have hdet : (M - M α α • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
    have hT : (M - M α α • (1 : Matrix (Fin n) (Fin n) ℂ)).BlockTriangular id :=
      hM.sub (blockTriangular_one.smul _)
    rw [det_of_isUpperTriangular hT]
    exact Finset.prod_eq_zero (Finset.mem_univ α) (by simp)
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : M *ᵥ v = M α α • v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv; exact hv
  -- the largest index in the support
  have hne : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hv0 (funext fun i => by simpa using h (Finset.mem_univ i))
  set k := (Finset.univ.filter fun i => v i ≠ 0).max' hne
  have hk : v k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hzero : ∀ i, k < i → v i = 0 := fun i hi => by
    by_contra h
    exact absurd (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (not_le.mpr hi)
  have hrow : (M *ᵥ v) k = M k k * v k := by
    rw [mulVec, dotProduct]
    rw [Finset.sum_eq_single k]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [show M k j = 0 from hM h, zero_mul]
      · rw [hzero j h, mul_zero]
    · simp
  rw [hMv, Pi.smul_apply, smul_eq_mul] at hrow
  have hkα : k = α := hd (mul_right_cancel₀ hk hrow).symm
  refine ⟨(v α)⁻¹ • v, ?_, fun i hi => ?_, ?_⟩
  · rw [← hkα] at *; simp [hk]
  · rw [← hkα] at hi; simp [hzero i hi]
  · rw [mulVec_smul, hMv, smul_comm]

/-- the same for lower triangular matrices, supported above `α` -/
theorem exists_eigvec_lower {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsLowerTriangular)
    (hd : Function.Injective fun i => M i i) (α : Fin n) :
    ∃ v : Fin n → ℂ, v α = 1 ∧ (∀ i, i < α → v i = 0) ∧ M *ᵥ v = M α α • v := by
  classical
  have hdet : (M - M α α • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
    have hT : (M - M α α • (1 : Matrix (Fin n) (Fin n) ℂ)).IsLowerTriangular :=
      hM.sub (blockTriangular_one.smul _)
    rw [det_of_isLowerTriangular _ hT]
    exact Finset.prod_eq_zero (Finset.mem_univ α) (by simp)
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : M *ᵥ v = M α α • v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv; exact hv
  have hne : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hv0 (funext fun i => by simpa using h (Finset.mem_univ i))
  set k := (Finset.univ.filter fun i => v i ≠ 0).min' hne
  have hk : v k ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hzero : ∀ i, i < k → v i = 0 := fun i hi => by
    by_contra h
    exact absurd (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (not_le.mpr hi)
  have hrow : (M *ᵥ v) k = M k k * v k := by
    rw [mulVec, dotProduct]
    rw [Finset.sum_eq_single k]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [hzero j h, mul_zero]
      · rw [show M k j = 0 from hM h, zero_mul]
    · simp
  rw [hMv, Pi.smul_apply, smul_eq_mul] at hrow
  have hkα : k = α := hd (mul_right_cancel₀ hk hrow).symm
  refine ⟨(v α)⁻¹ • v, ?_, fun i hi => ?_, ?_⟩
  · rw [← hkα] at *; simp [hk]
  · rw [← hkα] at hi; simp [hzero i hi]
  · rw [mulVec_smul, hMv, smul_comm]

/-- Frobenius solutions with a prescribed initial matrix of eigenvectors -/
theorem exists_frob_frame {C : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hC : ∀ i j, DifferentiableOn ℂ (fun ξ => C ξ i j) (ball 0 1)) {e : Fin n → ℂ}
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : ∀ j, C 0 *ᵥ Vᵀ j = e j • Vᵀ j)
    (hres : ∀ j, ∀ k : ℕ, 0 < k → ((e j + k) • (1 : Matrix (Fin n) (Fin n) ℂ) - C 0).det ≠ 0) :
    ∃ Y : Fin n → ℂ → Fin n → ℂ, (∀ j, DifferentiableOn ℂ (Y j) (ball 0 1)) ∧
      (∀ j, Y j 0 = Vᵀ j) ∧
      ∀ j, ∀ ξ ∈ ball (0 : ℂ) 1, ξ • deriv (Y j) ξ + e j • Y j ξ = C ξ *ᵥ Y j ξ := by
  choose Y hYd hY0 hY using fun j => exists_frobenius_solution one_pos C hC (hV j) (hres j)
  exact ⟨Y, hYd, hY0, hY⟩

/-- Lipschitz bound at the base point on a smaller closed disc -/
theorem exists_lip_zero {Y : ℂ → Fin n → ℂ} (hY : DifferentiableOn ℂ Y (ball 0 1)) {r : ℝ}
    (hr : r < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℂ, ‖ξ‖ ≤ r → ‖Y ξ - Y 0‖ ≤ K * ‖ξ‖ := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have hdd : DifferentiableOn ℂ (deriv Y) (ball 0 1) :=
    (hY.analyticOnNhd isOpen_ball).deriv.differentiableOn
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hdd.continuousOn.mono hsub)
  refine ⟨max K 0, le_max_right _ _, fun ξ hξ => ?_⟩
  have hξ' : ξ ∈ closedBall (0 : ℂ) r := by rwa [mem_closedBall, dist_zero_right]
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := Y) (s := closedBall (0 : ℂ) r)
    (C := max K 0) (fun x hx => hY.differentiableAt (isOpen_ball.mem_nhds (hsub hx)))
    (fun x hx => (hK x hx).trans (le_max_left _ _)) (convex_closedBall 0 r)
    (mem_closedBall_self ((norm_nonneg ξ).trans hξ) : (0 : ℂ) ∈ closedBall (0 : ℂ) r) hξ'
  simpa using this

theorem norm_apply_le_of_norm_le {v : Fin n → ℂ} {c : ℝ} (h : ‖v‖ ≤ c) (i : Fin n) : ‖v i‖ ≤ c :=
  (norm_le_pi_norm v i).trans h

/-! ### the system -/

section system

variable {m : ℕ} {x y : Fin m → ℝ}

theorem Interlacing.x_strictMono (h : Interlacing x y) : StrictMono x := fun i j hij =>
  (h.lt i).trans (h.lt_next i j hij)

theorem Interlacing.y_strictMono (h : Interlacing x y) : StrictMono y := fun i j hij =>
  (h.lt_next i j hij).trans (h.lt j)

theorem Interlacing.abs_x_sub_lt (h : Interlacing x y) (i j : Fin m) : |x i - x j| < 1 := by
  rw [abs_lt]
  have hw := h.wrap
  have hl := h.lt
  constructor
  · linarith [hl j, hw j i]
  · linarith [hl i, hw i j]

theorem Interlacing.abs_y_sub_lt (h : Interlacing x y) (i j : Fin m) : |y i - y j| < 1 := by
  rw [abs_lt]
  have hw := h.wrap
  have hl := h.lt
  constructor
  · linarith [hl i, hw j i]
  · linarith [hl j, hw i j]

theorem H0_blockTriangular (x y : Fin m → ℝ) : (H0 x y).BlockTriangular id := by
  intro i j hij
  simp only [H0, Matrix.sub_apply, diagonal_apply, of_apply]
  have h1 : i ≠ j := fun h => (lt_irrefl _ (h ▸ hij))
  have h2 : ¬ i < j := not_lt.mpr (le_of_lt hij)
  simp [h1, h2]

theorem H0_diag (x y : Fin m → ℝ) (i : Fin m) : H0 x y i i = x i := by
  simp [H0]

theorem H0_add_B_lower (x y : Fin m → ℝ) : (H0 x y + Bmat x y).IsLowerTriangular := by
  intro i j hij
  simp only [H0, Bmat, Matrix.add_apply, Matrix.sub_apply, diagonal_apply, of_apply,
    vecMulVec_apply, mul_one]
  have h1 : i ≠ j := fun h => (lt_irrefl _ (h ▸ hij))
  have h2 : i < j := hij
  simp [h1, h2]

theorem H0_add_B_diag (x y : Fin m → ℝ) (i : Fin m) : (H0 x y + Bmat x y) i i = y i := by
  simp [H0, Bmat, widths, vecMulVec_apply]

theorem sum_widths (x y : Fin m → ℝ) : ∑ i, widths x y i = (mass x y : ℂ) := by
  simp [widths, mass, Complex.ofReal_sum]

theorem Bmat_mulVec (x y : Fin m → ℝ) (v : Fin m → ℂ) :
    Bmat x y *ᵥ v = (∑ i, v i) • widths x y := by
  ext i
  simp only [Bmat, mulVec, dotProduct, vecMulVec_apply, mul_one, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `c − B` is invertible for `c ∉ {0, a}` -/
theorem det_smul_one_sub_B_ne_zero (x y : Fin m → ℝ) {c : ℂ} (hc0 : c ≠ 0)
    (hca : c ≠ mass x y) : (c • (1 : Matrix (Fin m) (Fin m) ℂ) - Bmat x y).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [sub_mulVec, smul_mulVec, one_mulVec, Bmat_mulVec, sub_eq_zero] at hv
  have hs : c * ∑ i, v i = (mass x y : ℂ) * ∑ i, v i := by
    have := congrArg (fun u : Fin m → ℂ => ∑ i, u i) hv
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_widths] at this
    rw [this]; ring
  have hs0 : ∑ i, v i = 0 := by
    have := sub_eq_zero.mpr hs
    rw [← sub_mul] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hca)
  rw [hs0, zero_smul] at hv
  exact hv0 (funext fun i => by
    have := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hc0)

/-- leading matrix at `0` -/
def C0f (x y : Fin m → ℝ) (ξ : ℂ) : Matrix (Fin m) (Fin m) ℂ := H0 x y + (ξ / (ξ - 1)) • Bmat x y

/-- leading matrix at `∞` (`ξ = 1/z`) -/
def CIf (x y : Fin m → ℝ) (ξ : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  -(H0 x y + (1 / (1 - ξ)) • Bmat x y)

/-- leading matrix at `1` (`t = z − 1`) -/
def C1f (x y : Fin m → ℝ) (t : ℂ) : Matrix (Fin m) (Fin m) ℂ := Bmat x y + (t / (1 + t)) • H0 x y

theorem norm_lt_one_ne {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : ξ - 1 ≠ 0 ∧ 1 - ξ ≠ 0 ∧ 1 + ξ ≠ 0 := by
  rw [mem_ball_zero_iff] at hξ
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : ξ = 1 := by linear_combination h
    rw [this, norm_one] at hξ; exact lt_irrefl _ hξ
  · have : ξ = 1 := by linear_combination -h
    rw [this, norm_one] at hξ; exact lt_irrefl _ hξ
  · have : ξ = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hξ; exact lt_irrefl _ hξ

theorem C0f_hol (x y : Fin m → ℝ) (i j : Fin m) :
    DifferentiableOn ℂ (fun ξ => C0f x y ξ i j) (ball 0 1) := by
  intro ξ hξ
  have h := (norm_lt_one_ne hξ).1
  simp only [C0f, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply DifferentiableAt.differentiableWithinAt
  fun_prop (disch := exact h)

theorem CIf_hol (x y : Fin m → ℝ) (i j : Fin m) :
    DifferentiableOn ℂ (fun ξ => CIf x y ξ i j) (ball 0 1) := by
  intro ξ hξ
  have h := (norm_lt_one_ne hξ).2.1
  simp only [CIf, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply DifferentiableAt.differentiableWithinAt
  fun_prop (disch := exact h)

theorem C1f_hol (x y : Fin m → ℝ) (i j : Fin m) :
    DifferentiableOn ℂ (fun t => C1f x y t i j) (ball 0 1) := by
  intro t ht
  have h := (norm_lt_one_ne ht).2.2
  simp only [C1f, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply DifferentiableAt.differentiableWithinAt
  fun_prop (disch := exact h)

theorem C0f_zero (x y : Fin m → ℝ) : C0f x y 0 = H0 x y := by simp [C0f]

theorem CIf_zero (x y : Fin m → ℝ) : CIf x y 0 = -(H0 x y + Bmat x y) := by simp [CIf]

theorem C1f_zero (x y : Fin m → ℝ) : C1f x y 0 = Bmat x y := by simp [C1f]

theorem Interlacing.x_cast_injective (h : Interlacing x y) :
    Function.Injective fun i => ((x i : ℝ) : ℂ) := fun i j hij =>
  h.x_strictMono.injective (Complex.ofReal_injective hij)

theorem Interlacing.y_cast_injective (h : Interlacing x y) :
    Function.Injective fun i => ((y i : ℝ) : ℂ) := fun i j hij =>
  h.y_strictMono.injective (Complex.ofReal_injective hij)

/-- Frobenius data at `0` -/
theorem frob0_data (h : Interlacing x y) : ∃ Y : Fin m → ℂ → Fin m → ℂ,
    (∀ α, DifferentiableOn ℂ (Y α) (ball 0 1)) ∧
    (∀ α, ∀ ξ ∈ ball (0 : ℂ) 1, ξ • deriv (Y α) ξ + ((x α : ℝ) : ℂ) • Y α ξ = C0f x y ξ *ᵥ Y α ξ) ∧
    (∀ α i, α < i → Y α 0 i = 0) ∧ IsUnit (ofCols Y 0).det := by
  have hd : Function.Injective fun i => H0 x y i i := by
    simpa only [H0_diag] using h.x_cast_injective
  choose v hv1 hv0 hv using exists_eigvec_upper (H0_blockTriangular x y) hd
  set V : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i α => v α i
  have hVc : ∀ α, Vᵀ α = v α := fun α => rfl
  have hV : ∀ α, C0f x y 0 *ᵥ Vᵀ α = ((x α : ℝ) : ℂ) • Vᵀ α := fun α => by
    rw [hVc, C0f_zero, hv, H0_diag]
  have hres : ∀ α, ∀ k : ℕ, 0 < k →
      ((((x α : ℝ) : ℂ) + k) • (1 : Matrix (Fin m) (Fin m) ℂ) - C0f x y 0).det ≠ 0 := by
    intro α
    have := nonresonant_of_upperTriangular (H0_blockTriangular x y) (fun i j => by
      simpa [H0_diag] using h.abs_x_sub_lt i j) α
    rwa [H0_diag, ← C0f_zero] at this
  obtain ⟨Y, hYd, hY0, hY⟩ := exists_frob_frame (C0f_hol x y) hV hres
  refine ⟨Y, hYd, hY, fun α i hi => by rw [hY0, hVc, hv0 α i hi], ?_⟩
  have hVeq : ofCols Y 0 = V := by
    ext i α; simp only [ofCols, of_apply, hY0, hVc]; rfl
  have hT : V.BlockTriangular id := fun i α hi => hv0 α i hi
  rw [hVeq, det_of_isUpperTriangular hT]
  simp [V, hv1]

/-- Frobenius data at `∞` (`ξ = 1/z`, exponents `−y`) -/
theorem frobI_data (h : Interlacing x y) : ∃ Y : Fin m → ℂ → Fin m → ℂ,
    (∀ α, DifferentiableOn ℂ (Y α) (ball 0 1)) ∧
    (∀ α, ∀ ξ ∈ ball (0 : ℂ) 1, ξ • deriv (Y α) ξ + (-((y α : ℝ) : ℂ)) • Y α ξ =
      CIf x y ξ *ᵥ Y α ξ) ∧
    (∀ α i, i < α → Y α 0 i = 0) ∧ IsUnit (ofCols Y 0).det := by
  set M := -(H0 x y + Bmat x y)
  have hML : M.IsLowerTriangular := (H0_add_B_lower x y).neg
  have hMd : ∀ i, M i i = -((y i : ℝ) : ℂ) := fun i => by
    simp only [M, Matrix.neg_apply, H0_add_B_diag]
  have hd : Function.Injective fun i => M i i := by
    intro i j hij
    simp only [hMd, neg_inj] at hij
    exact h.y_cast_injective hij
  choose v hv1 hv0 hv using exists_eigvec_lower hML hd
  set V : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i α => v α i
  have hVc : ∀ α, Vᵀ α = v α := fun α => rfl
  have hV : ∀ α, CIf x y 0 *ᵥ Vᵀ α = (-((y α : ℝ) : ℂ)) • Vᵀ α := fun α => by
    rw [hVc, CIf_zero, hv, hMd]
  have hres : ∀ α, ∀ k : ℕ, 0 < k →
      (((-((y α : ℝ) : ℂ)) + k) • (1 : Matrix (Fin m) (Fin m) ℂ) - CIf x y 0).det ≠ 0 := by
    intro α
    rw [CIf_zero]
    have := nonresonant_of_lowerTriangular hML (fun i j => by
      rw [hMd, hMd]
      simp only [Complex.neg_re, Complex.ofReal_re]
      rw [show -y i - -y j = y j - y i by ring]
      exact h.abs_y_sub_lt j i) α
    rwa [hMd] at this
  obtain ⟨Y, hYd, hY0, hY⟩ := exists_frob_frame (CIf_hol x y) hV hres
  refine ⟨Y, hYd, hY, fun α i hi => by rw [hY0, hVc, hv0 α i hi], ?_⟩
  have hVeq : ofCols Y 0 = V := by
    ext i α; simp only [ofCols, of_apply, hY0, hVc]; rfl
  have hT : V.IsLowerTriangular := fun i α hi => hv0 α i hi
  rw [hVeq, det_of_isLowerTriangular _ hT]
  simp [V, hv1]

/-- exponents at `1` -/
def e1 (x y : Fin m → ℝ) (hm : 0 < m) : Fin m → ℂ := fun α =>
  if α = ⟨0, hm⟩ then (mass x y : ℂ) else 0

/-- eigenbasis of `B`: the widths, then `e_j − e_0` -/
def Pmat (x y : Fin m → ℝ) (hm : 0 < m) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i α =>
  if α = ⟨0, hm⟩ then widths x y i else
    (if i = α then 1 else 0) - (if i = ⟨0, hm⟩ then 1 else 0)

theorem Bmat_Pmat_col (x y : Fin m → ℝ) (hm : 0 < m) (α : Fin m) :
    Bmat x y *ᵥ (Pmat x y hm)ᵀ α = e1 x y hm α • (Pmat x y hm)ᵀ α := by
  rw [Bmat_mulVec]
  by_cases hα : α = ⟨0, hm⟩
  · have : (Pmat x y hm)ᵀ α = widths x y := by ext i; simp [Pmat, hα]
    rw [this, sum_widths, e1, if_pos hα]
  · have h0 : ∑ i, (Pmat x y hm)ᵀ α i = 0 := by
      simp [Pmat, hα, Finset.sum_sub_distrib]
    rw [h0, zero_smul, e1, if_neg hα, zero_smul]

theorem isUnit_det_Pmat (h : Interlacing x y) (hm : 0 < m) : IsUnit (Pmat x y hm).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  set o : Fin m := ⟨0, hm⟩
  have hcol : ∀ α, ∑ i, Pmat x y hm i α = e1 x y hm α := by
    intro α
    by_cases hα : α = o
    · simp [Pmat, e1, hα, o, sum_widths]
    · simp [Pmat, e1, hα, o, Finset.sum_sub_distrib]
  have hsum : ∑ i, (Pmat x y hm *ᵥ c) i = c o * (mass x y : ℂ) := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol]
    rw [Finset.sum_eq_single o (fun α _ hα => by simp [e1, hα, o]) (by simp)]
    simp [e1, o, mul_comm]
  have hmass : (mass x y : ℂ) ≠ 0 := by exact_mod_cast (h.mass_pos hm).ne'
  have hco : c o = 0 := by
    rw [hc] at hsum
    simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
    exact (mul_eq_zero.mp hsum.symm).resolve_right hmass
  apply hc0
  funext i
  by_cases hi : i = o
  · rw [hi, hco]; rfl
  · have hrow : (Pmat x y hm *ᵥ c) i = widths x y i * c o + c i := by
      simp only [mulVec, dotProduct]
      have hi' : i ≠ ⟨0, hm⟩ := hi
      rw [Fintype.sum_eq_add o i (Ne.symm hi) (fun α ⟨h1, h2⟩ => by
        have h1' : α ≠ ⟨0, hm⟩ := h1
        simp [Pmat, h1', Ne.symm h2, hi'])]
      have e1 : Pmat x y hm i o = widths x y i := by simp [Pmat, o]
      have e2 : Pmat x y hm i i = 1 := by simp [Pmat, hi']
      rw [e1, e2, one_mul]
    have := congrFun hc i
    rw [hrow, hco, mul_zero, zero_add] at this
    exact this

/-- Frobenius data at `1` (`t = z − 1`, exponents `a, 0, …, 0`, initial matrix `P`) -/
theorem frob1_data (h : Interlacing x y) (hm : 0 < m) : ∃ Y : Fin m → ℂ → Fin m → ℂ,
    (∀ α, DifferentiableOn ℂ (Y α) (ball 0 1)) ∧
    (∀ α, ∀ t ∈ ball (0 : ℂ) 1, t • deriv (Y α) t + e1 x y hm α • Y α t = C1f x y t *ᵥ Y α t) ∧
    ofCols Y 0 = Pmat x y hm := by
  have hV : ∀ α, C1f x y 0 *ᵥ (Pmat x y hm)ᵀ α = e1 x y hm α • (Pmat x y hm)ᵀ α := fun α => by
    rw [C1f_zero, Bmat_Pmat_col]
  have ha0 := h.mass_pos hm
  have ha1 := h.mass_lt_one
  have hres : ∀ α, ∀ k : ℕ, 0 < k →
      ((e1 x y hm α + k) • (1 : Matrix (Fin m) (Fin m) ℂ) - C1f x y 0).det ≠ 0 := by
    intro α k hk
    rw [C1f_zero]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    apply det_smul_one_sub_B_ne_zero
    · by_cases hα : α = ⟨0, hm⟩
      · rw [e1, if_pos hα]
        intro h0
        have := congrArg Complex.re h0
        simp at this; linarith
      · rw [e1, if_neg hα, zero_add]; exact_mod_cast hk.ne'
    · by_cases hα : α = ⟨0, hm⟩
      · rw [e1, if_pos hα]
        intro h0
        have := congrArg Complex.re h0
        simp at this; linarith
      · rw [e1, if_neg hα, zero_add]
        intro h0
        have := congrArg Complex.re h0
        simp at this; linarith
  obtain ⟨Y, hYd, hY0, hY⟩ := exists_frob_frame (C1f_hol x y) hV hres
  refine ⟨Y, hYd, hY, ?_⟩
  ext i α; simp only [ofCols, of_apply, hY0]; rfl

end system

end Fuchs
