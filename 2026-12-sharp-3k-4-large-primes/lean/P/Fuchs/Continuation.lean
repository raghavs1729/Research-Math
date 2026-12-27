import P.Fuchs.Frobenius
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv

/-!
# M4 piece 2: continuation on half-planes and connection matrices (B2.3b–c)

Source: geometry/unitarytest.md l.52–63 and l.81–86 ("Analytically continue a basis of solutions
about loops at an ordinary base point"). MISSING M4 piece 2: instead of the fundamental group, work
on the two half-planes `Im z > 0`, `Im z < 0` (simply connected), and record connection matrices.

Route chosen: the half-plane is the image of the unit disc under a Möbius map, and a holomorphic
linear system pulled back to the disc is again holomorphic there; `exists_solution_ball` (full radius)
then gives a global solution on the half-plane. Uniqueness is the identity theorem.

* `solution_unique`: two holomorphic solutions of `Y' = A Y` on a preconnected open set that agree
  at one point agree everywhere;
* `exists_solution_upperHalfPlane`, `exists_solution_lowerHalfPlane`: global solutions on the
  half-planes;
* `exists_connection`: two matrix solutions of `Φ' = A Φ` on a preconnected open set, the second
  invertible at one point, differ by a constant right factor `Φ₁ = Φ₂ T`.
-/

open Matrix Metric Set Filter Topology

namespace Fuchs

variable {n : ℕ}

/-- Uniqueness of solutions of a holomorphic linear system on a connected open set. -/
theorem solution_unique {U : Set ℂ} (hU : IsPreconnected U) (ho : IsOpen U)
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) U)
    {Y₁ Y₂ : ℂ → Fin n → ℂ} (h₁ : DifferentiableOn ℂ Y₁ U) (h₂ : DifferentiableOn ℂ Y₂ U)
    (hY₁ : ∀ z ∈ U, deriv Y₁ z = A z *ᵥ Y₁ z) (hY₂ : ∀ z ∈ U, deriv Y₂ z = A z *ᵥ Y₂ z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h : Y₁ z₀ = Y₂ z₀) : EqOn Y₁ Y₂ U := by
  set D : ℂ → Fin n → ℂ := fun z => Y₁ z - Y₂ z
  have hD : DifferentiableOn ℂ D U := h₁.sub h₂
  have hD' : ∀ z ∈ U, HasDerivAt D (A z *ᵥ D z) z := by
    intro z hz
    have d₁ := (h₁.differentiableAt (ho.mem_nhds hz)).hasDerivAt
    have d₂ := (h₂.differentiableAt (ho.mem_nhds hz)).hasDerivAt
    have := d₁.sub d₂
    rwa [hY₁ z hz, hY₂ z hz, ← mulVec_sub] at this
  -- local vanishing near `z₀` by Grönwall on segments
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp ho z₀ hz₀
  have hcb : closedBall z₀ (r / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hrU
  have hAc : ContinuousOn (fun z => ∑ i, ∑ j, ‖A z i j‖) (closedBall z₀ (r / 2)) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hA i j).continuousOn.mono hcb).norm
  obtain ⟨L, hL⟩ := (isCompact_closedBall z₀ (r / 2)).exists_bound_of_continuousOn hAc
  have hloc : ∀ z ∈ ball z₀ (r / 2), D z = 0 := by
    intro z hz
    set γ : ℝ → ℂ := fun t => z₀ + (t : ℂ) * (z - z₀)
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall z₀ (r / 2) := by
      intro t ht
      rw [mem_closedBall, dist_eq_norm]
      simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      have := (mem_ball.mp hz).le
      rw [dist_eq_norm] at this
      nlinarith [ht.2, norm_nonneg (z - z₀)]
    have hγd : ∀ t : ℝ, HasDerivAt γ (z - z₀) t := by
      intro t
      have := ((hasDerivAt_id (t : ℂ)).mul_const (z - z₀)).comp_ofReal
      simpa [γ] using this.const_add z₀
    set d : ℝ → Fin n → ℂ := fun t => D (γ t)
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d ((z - z₀) • (A (γ t) *ᵥ D (γ t))) t :=
      fun t ht => (hD' (γ t) (hcb (hγ t ht))).scomp t (hγd t)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := d) (δ := 0) (ε := 0)
      (K := ‖z - z₀‖ * |L|) (a := 0) (b := 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [d, γ, D, h])
      (fun t ht => by
        rw [add_zero, norm_smul]
        have h1 := norm_mulVec_le (A (γ t)) (D (γ t))
        have h2 := hL (γ t) (hγ t (Ico_subset_Icc_self ht))
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
        calc ‖z - z₀‖ * ‖A (γ t) *ᵥ D (γ t)‖ ≤ ‖z - z₀‖ * (L * ‖D (γ t)‖) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2
                (norm_nonneg _))) (norm_nonneg _)
          _ ≤ ‖z - z₀‖ * |L| * ‖d t‖ := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self L)
                (norm_nonneg _)) (norm_nonneg _))
    have := hgr 1 ⟨zero_le_one, le_rfl⟩
    rw [gronwallBound_ε0_δ0] at this
    have h1 : d 1 = D z := by simp [d, γ]
    rw [h1] at this
    exact norm_le_zero_iff.mp this
  have hev : D =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [ball_mem_nhds z₀ (half_pos hr)] with z hz
    exact hloc z hz
  have := (hD.analyticOnNhd ho).eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz₀ hev
  intro z hz
  exact sub_eq_zero.mp (this hz)

/-- Transfer of `exists_solution_ball` along a holomorphic map `φ` from the unit disc onto `U`
with a holomorphic left inverse `ψ`. -/
theorem exists_solution_of_leftInverse {U : Set ℂ} (ho : IsOpen U)
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) U)
    {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφU : MapsTo φ (ball 0 1) U)
    (hψ : DifferentiableOn ℂ ψ U) (hψU : MapsTo ψ U (ball 0 1)) (hφψ : ∀ z ∈ U, φ (ψ z) = z)
    {z₀ : ℂ} (_hz₀ : z₀ ∈ U) (hψ0 : ψ z₀ = 0) (v : Fin n → ℂ) :
    ∃ Y : ℂ → Fin n → ℂ, DifferentiableOn ℂ Y U ∧ Y z₀ = v ∧
      ∀ z ∈ U, deriv Y z = A z *ᵥ Y z := by
  set B : ℂ → Matrix (Fin n) (Fin n) ℂ := fun ζ => deriv φ ζ • A (φ ζ)
  have hdφ : DifferentiableOn ℂ (deriv φ) (ball 0 1) :=
    (hφ.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hB : ∀ i j, DifferentiableOn ℂ (fun ζ => B ζ i j) (ball 0 1) := fun i j =>
    (hdφ.mul ((hA i j).comp hφ hφU)).congr fun ζ _ => by simp [B]
  obtain ⟨W, hWd, hW0, hW⟩ := exists_solution_ball one_pos B hB v
  refine ⟨fun z => W (ψ z), hWd.comp hψ hψU, by simp [hψ0, hW0], fun z hz => ?_⟩
  have hψz : HasDerivAt ψ (deriv ψ z) z :=
    (hψ.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have hφz : HasDerivAt φ (deriv φ (ψ z)) (ψ z) :=
    (hφ.differentiableAt (isOpen_ball.mem_nhds (hψU hz))).hasDerivAt
  have hWz : HasDerivAt W (deriv W (ψ z)) (ψ z) :=
    (hWd.differentiableAt (isOpen_ball.mem_nhds (hψU hz))).hasDerivAt
  have hone : deriv φ (ψ z) * deriv ψ z = 1 := by
    have h1 : HasDerivAt (φ ∘ ψ) (deriv φ (ψ z) * deriv ψ z) z := hφz.comp z hψz
    have h2 : HasDerivAt (φ ∘ ψ) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq
      (by filter_upwards [ho.mem_nhds hz] with w hw; exact hφψ w hw)
    exact h1.unique h2
  show deriv (W ∘ ψ) z = A z *ᵥ W (ψ z)
  rw [(hWz.scomp z hψz).deriv, hW _ (hψU hz)]
  simp only [B, smul_mulVec, smul_smul, hφψ z hz, ]
  rw [mul_comm, hone, one_smul]

theorem moebius_im_pos {z₀ ζ : ℂ} (hz₀ : 0 < z₀.im) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    0 < ((z₀ - (starRingEnd ℂ) z₀ * ζ) / (1 - ζ)).im := by
  have hn : 1 - ζ ≠ 0 := fun h => by
    have : ζ = 1 := by linear_combination -h
    rw [this, mem_ball_zero_iff, norm_one] at hζ; exact lt_irrefl _ hζ
  have hζ2 : ζ.re * ζ.re + ζ.im * ζ.im < 1 := by
    have := mem_ball_zero_iff.mp hζ
    have h2 : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
    rwa [Complex.sq_norm, Complex.normSq_apply] at h2
  have hpos : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr hn
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ hpos
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im]
  linarith [mul_pos hz₀ (sub_pos.mpr hζ2)]

theorem moebius_norm_lt {z₀ z : ℂ} (hz₀ : 0 < z₀.im) (hz : 0 < z.im) :
    ‖z - z₀‖ < ‖z - (starRingEnd ℂ) z₀‖ := by
  have h : ‖z - z₀‖ ^ 2 < ‖z - (starRingEnd ℂ) z₀‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    linarith [mul_pos hz hz₀]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem sub_conj_ne_zero {z₀ z : ℂ} (hz₀ : 0 < z₀.im) (hz : 0 < z.im) :
    z - (starRingEnd ℂ) z₀ ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.zero_im, Complex.conj_im] at this
  linarith

theorem moebius_left_inverse {z₀ z : ℂ} (hz₀ : 0 < z₀.im) (hz : 0 < z.im) :
    (z₀ - (starRingEnd ℂ) z₀ * ((z - z₀) / (z - (starRingEnd ℂ) z₀))) /
      (1 - (z - z₀) / (z - (starRingEnd ℂ) z₀)) = z := by
  have h := sub_conj_ne_zero hz₀ hz
  have h0 := sub_conj_ne_zero hz₀ hz₀
  have : 1 - (z - z₀) / (z - (starRingEnd ℂ) z₀) =
      (z₀ - (starRingEnd ℂ) z₀) / (z - (starRingEnd ℂ) z₀) := by
    field_simp; ring
  rw [this, div_div_eq_mul_div, div_eq_iff h0]
  field_simp
  ring

/-- Global solution on the upper half-plane. -/
theorem exists_solution_upperHalfPlane {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z | 0 < z.im})
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) (v : Fin n → ℂ) :
    ∃ Y : ℂ → Fin n → ℂ, DifferentiableOn ℂ Y {z | 0 < z.im} ∧ Y z₀ = v ∧
      ∀ z, 0 < z.im → deriv Y z = A z *ᵥ Y z := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨w₀, hw₀⟩ : ∃ w : ℂ, (starRingEnd ℂ) z₀ = w := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → ℂ, φ = fun ζ => (z₀ - w₀ * ζ) / (1 - ζ) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ → ℂ, ψ = fun z => (z - z₀) / (z - w₀) := ⟨_, rfl⟩
  have hne : ∀ z : ℂ, 0 < z.im → z - w₀ ≠ 0 := fun z hz => hw₀ ▸ sub_conj_ne_zero hz₀ hz
  have h1ζ : ∀ ζ ∈ ball (0 : ℂ) 1, 1 - ζ ≠ 0 := fun ζ hζ h => by
    have : ζ = 1 := by linear_combination -h
    rw [this, mem_ball_zero_iff, norm_one] at hζ; exact lt_irrefl _ hζ
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    rw [hφ]
    intro ζ hζ
    have h := h1ζ ζ hζ
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := exact h)
  have hψd : DifferentiableOn ℂ ψ {z | 0 < z.im} := by
    rw [hψ]
    intro z hz
    have h := hne z hz
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := exact h)
  have hφU : MapsTo φ (ball 0 1) {z | 0 < z.im} := by
    rw [hφ, ← hw₀]; exact fun ζ hζ => moebius_im_pos hz₀ hζ
  have hψU : MapsTo ψ {z | 0 < z.im} (ball 0 1) := by
    intro z hz
    have hz' : 0 < z.im := hz
    rw [hψ, mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr (hne z hz')), ← hw₀]
    exact moebius_norm_lt hz₀ hz'
  have hφψ : ∀ z ∈ {z : ℂ | 0 < z.im}, φ (ψ z) = z := by
    intro z hz; rw [hφ, hψ, ← hw₀]; exact moebius_left_inverse hz₀ hz
  have hψ0 : ψ z₀ = 0 := by rw [hψ]; simp
  obtain ⟨Y, hY1, hY2, hY3⟩ :=
    exists_solution_of_leftInverse ho hA hφd hφU hψd hψU hφψ hz₀ hψ0 v
  exact ⟨Y, hY1, hY2, fun z hz => hY3 z hz⟩

/-- Global solution on the lower half-plane (by `z ↦ −z`). -/
theorem exists_solution_lowerHalfPlane {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z | z.im < 0})
    {z₀ : ℂ} (hz₀ : z₀.im < 0) (v : Fin n → ℂ) :
    ∃ Y : ℂ → Fin n → ℂ, DifferentiableOn ℂ Y {z | z.im < 0} ∧ Y z₀ = v ∧
      ∀ z, z.im < 0 → deriv Y z = A z *ᵥ Y z := by
  have hmaps : MapsTo (fun z : ℂ => -z) {z | 0 < z.im} {z | z.im < 0} := fun z hz => by
    simp only [mem_ofPred_eq, Complex.neg_im] at hz ⊢; linarith
  have hA' : ∀ i j, DifferentiableOn ℂ (fun z => (-A (-z)) i j) {z | 0 < z.im} := fun i j =>
    ((hA i j).comp differentiable_neg.differentiableOn hmaps).neg.congr fun z _ => by simp
  obtain ⟨W, hWd, hW0, hW⟩ := exists_solution_upperHalfPlane hA' (z₀ := -z₀)
    (by simp only [Complex.neg_im]; linarith) v
  have hmaps' : MapsTo (fun z : ℂ => -z) {z | z.im < 0} {z | 0 < z.im} := fun z hz => by
    simp only [mem_ofPred_eq, Complex.neg_im] at hz ⊢; linarith
  refine ⟨fun z => W (-z), hWd.comp differentiable_neg.differentiableOn hmaps',
    by simp [hW0], fun z hz => ?_⟩
  rw [deriv_comp_neg, hW (-z) (by simp only [Complex.neg_im]; linarith), neg_neg, neg_mulVec,
    neg_neg]

/-- Connection matrix between two matrix solutions. -/
theorem exists_connection {U : Set ℂ} (hU : IsPreconnected U) (ho : IsOpen U)
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) U)
    {Φ₁ Φ₂ : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (h₁ : ∀ j, DifferentiableOn ℂ (fun z => (Φ₁ z)ᵀ j) U)
    (h₂ : ∀ j, DifferentiableOn ℂ (fun z => (Φ₂ z)ᵀ j) U)
    (hΦ₁ : ∀ j, ∀ z ∈ U, deriv (fun z => (Φ₁ z)ᵀ j) z = A z *ᵥ (Φ₁ z)ᵀ j)
    (hΦ₂ : ∀ j, ∀ z ∈ U, deriv (fun z => (Φ₂ z)ᵀ j) z = A z *ᵥ (Φ₂ z)ᵀ j)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hinv : IsUnit (Φ₂ z₀).det) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ, ∀ z ∈ U, Φ₁ z = Φ₂ z * T := by
  set T := (Φ₂ z₀)⁻¹ * Φ₁ z₀
  have hcol : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n), (M * T)ᵀ j = ∑ k, T k j • Mᵀ k := by
    intro M j; ext i
    rw [transpose_apply, Matrix.mul_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, transpose_apply, smul_eq_mul, mul_comm]
  refine ⟨T, fun z hz => ?_⟩
  have key : ∀ j, EqOn (fun z => (Φ₁ z)ᵀ j) (fun z => (Φ₂ z * T)ᵀ j) U := by
    intro j
    have hd : ∀ w ∈ U, HasDerivAt (fun z => (Φ₂ z * T)ᵀ j) (A w *ᵥ (Φ₂ w * T)ᵀ j) w := by
      intro w hw
      simp_rw [hcol]
      have := HasDerivAt.sum (u := Finset.univ) (fun k _ => by
        have := (((h₂ k).differentiableAt (ho.mem_nhds hw)).hasDerivAt).const_smul (T k j)
        rwa [hΦ₂ k w hw] at this)
      convert this using 1
      · ext z; simp
      · simp [mulVec_sum, mulVec_smul]
    refine solution_unique hU ho hA (h₁ j) (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (hΦ₁ j) (fun w hw => (hd w hw).deriv) hz₀ ?_
    simp only [T, ← Matrix.mul_assoc, mul_nonsing_inv _ hinv, Matrix.one_mul]
  ext i j
  have := congrFun (key j hz) i
  simpa using this

end Fuchs
