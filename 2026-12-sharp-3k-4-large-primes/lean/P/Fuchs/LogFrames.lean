import P.Fuchs.LocalFrames
import Mathlib.Analysis.Complex.Convex

/-!
# The local frames in logarithmic coordinates

In the chart `z = c + e^w` system (3) reads `dF/dw = Aw c w · F`, `Aw c w = e^w · sysA (c + e^w)`.
The Frobenius bases become matrix solutions on half-planes, multiplied by a constant diagonal matrix
under `w ↦ w + 2πi`:
* `exists_log0` (`c = 0`, `Re w < 0`, monodromy `diag e^{2πi x}`),
* `exists_logI` (`c = 0`, `Re w > 0`, monodromy `diag e^{2πi y}`),
* `exists_log1` (`c = 1`, `Re w < 0`, monodromy `diag (e^{2πia}, 1, …, 1)`, form `W(e^w) e^{wB} P`).
-/

open Matrix Metric Set

noncomputable section

namespace Fuchs

variable {n m : ℕ} {x y : Fin m → ℝ}

theorem IsSol.comp {A W : ℂ → Matrix (Fin n) (Fin n) ℂ} {U V : Set ℂ} (h : IsSol A W V)
    (hV : IsOpen V) {ψ dψ : ℂ → ℂ} (hψ : ∀ z ∈ U, HasDerivAt ψ (dψ z) z) (hm : MapsTo ψ U V) :
    IsSol (fun z => dψ z • A (ψ z)) (fun z => W (ψ z)) U := by
  intro j
  have hd : ∀ z ∈ U, HasDerivAt (fun z => (W (ψ z))ᵀ j) ((dψ z • A (ψ z)) *ᵥ (W (ψ z))ᵀ j) z := by
    intro z hz
    have := (h.hasDerivAt_col hV (hm hz) j).scomp z (hψ z hz)
    rw [smul_mulVec]; exact this
  exact ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, fun z hz => (hd z hz).deriv⟩

/-- coefficient in the chart `z = c + e^w` -/
def Aw (x y : Fin m → ℝ) (c : ℂ) (w : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Complex.exp w • sysA x y (c + Complex.exp w)

theorem sysA_differentiableAt (x y : Fin m → ℝ) (i j : Fin m) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    DifferentiableAt ℂ (fun z => sysA x y z i j) z := by
  have h1' : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  simp only [sysA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop (disch := assumption)

theorem Aw_differentiableAt (x y : Fin m → ℝ) (i j : Fin m) {c w : ℂ}
    (h0 : c + Complex.exp w ≠ 0) (h1 : c + Complex.exp w ≠ 1) :
    DifferentiableAt ℂ (fun w => Aw x y c w i j) w := by
  have := (sysA_differentiableAt x y i j h0 h1).comp w
    (((Complex.differentiable_exp).const_add c) w)
  simp only [Aw, Matrix.smul_apply, smul_eq_mul]
  exact Complex.differentiable_exp.differentiableAt.mul this

theorem exp_mem_ball {w : ℂ} (hw : w.re < 0) : Complex.exp w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hw

theorem exp_ne_one_of_re {w : ℂ} (hw : w.re ≠ 0) : Complex.exp w ≠ 1 := fun h => by
  have := congrArg norm h
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at this
  exact hw this

/-- matrix of the Frobenius basis: `Y(t) · diag e^{e_α s}` -/
def fr (e : Fin m → ℂ) (Y : Fin m → ℂ → Fin m → ℂ) (s t : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ofCols Y t * diagonal fun α => Complex.exp (e α * s)

theorem fr_eq (e : Fin m → ℂ) (Y : Fin m → ℂ → Fin m → ℂ) (φ L : ℂ → ℂ) (w : ℂ) :
    ofCols (fun j z => Complex.exp (e j * L z) • Y j (φ z)) w = fr e Y (L w) (φ w) := by
  ext i α
  simp [fr, ofCols, mul_diagonal, mul_comm]

theorem fr_apply (e : Fin m → ℂ) (Y : Fin m → ℂ → Fin m → ℂ) (s t : ℂ) (i α : Fin m) :
    fr e Y s t i α = Y α t i * Complex.exp (e α * s) := by
  simp [fr, ofCols, mul_diagonal]

/-- a frame with nonsingular initial matrix is invertible somewhere near the puncture -/
theorem exists_det_ne_zero_near {Y : Fin m → ℂ → Fin m → ℂ}
    (hY : ∀ α, DifferentiableOn ℂ (Y α) (ball 0 1)) (h0 : IsUnit (ofCols Y 0).det) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, ‖t‖ < δ → IsUnit (ofCols Y t).det := by
  have hc : ContinuousAt (fun t => (ofCols Y t).det) 0 := by
    have hdet : Continuous fun M : Matrix (Fin m) (Fin m) ℂ => M.det := continuous_id.matrix_det
    refine hdet.continuousAt.comp (f := fun t => ofCols Y t) ?_
    rw [ContinuousAt]
    refine tendsto_pi_nhds.mpr ?_; intro i
    refine tendsto_pi_nhds.mpr ?_; intro α
    have := ((hY α).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
    exact (continuousAt_pi.mp this) i
  have := hc.eventually_ne (isUnit_iff_ne_zero.mp h0)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp this
  exact ⟨δ, hδ, fun t ht => isUnit_iff_ne_zero.mpr (h (by rwa [dist_zero_right]))⟩

theorem isUnit_det_fr {e : Fin m → ℂ} {Y : Fin m → ℂ → Fin m → ℂ} {s t : ℂ}
    (h : IsUnit (ofCols Y t).det) : IsUnit (fr e Y s t).det := by
  rw [fr, det_mul, det_diagonal]
  exact h.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _))

theorem fr_add_period (e : Fin m → ℂ) (Y : Fin m → ℂ → Fin m → ℂ) (s t c : ℂ) :
    fr e Y (s + c) t = fr e Y s t * diagonal fun α => Complex.exp (e α * c) := by
  rw [fr, fr, Matrix.mul_assoc, diagonal_mul_diagonal]
  congr 2; funext α; rw [← Complex.exp_add]; congr 1; ring

theorem isOpen_re_neg : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
theorem isOpen_re_pos : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
theorem preconnected_re_neg : IsPreconnected {w : ℂ | w.re < 0} :=
  (convex_halfSpace_re_lt (r := 0)).isPreconnected
theorem preconnected_re_pos : IsPreconnected {w : ℂ | 0 < w.re} :=
  (convex_halfSpace_re_gt (r := 0)).isPreconnected

theorem Aw0_hol_neg (x y : Fin m → ℝ) (i j : Fin m) :
    DifferentiableOn ℂ (fun w => Aw x y 0 w i j) {w | w.re < 0} := fun w hw =>
  (Aw_differentiableAt x y i j (by rw [zero_add]; exact Complex.exp_ne_zero w)
    (by rw [zero_add]; exact exp_ne_one_of_re (ne_of_lt hw))).differentiableWithinAt

theorem Aw0_hol_pos (x y : Fin m → ℝ) (i j : Fin m) :
    DifferentiableOn ℂ (fun w => Aw x y 0 w i j) {w | 0 < w.re} := fun w hw =>
  (Aw_differentiableAt x y i j (by rw [zero_add]; exact Complex.exp_ne_zero w)
    (by rw [zero_add]; exact exp_ne_one_of_re (ne_of_gt hw))).differentiableWithinAt

theorem one_add_exp_ne {w : ℂ} (hw : w.re < 0) :
    1 + Complex.exp w ≠ 0 ∧ 1 + Complex.exp w ≠ 1 :=
  ⟨(norm_lt_one_ne (exp_mem_ball hw)).2.2, fun h => Complex.exp_ne_zero w (by linear_combination h)⟩

theorem Aw1_hol_neg (x y : Fin m → ℝ) (i j : Fin m) :
    DifferentiableOn ℂ (fun w => Aw x y 1 w i j) {w | w.re < 0} := fun w hw =>
  (Aw_differentiableAt x y i j (one_add_exp_ne hw).1 (one_add_exp_ne hw).2).differentiableWithinAt

/-- the frame at `0` -/
theorem exists_log0 (h : Interlacing x y) : ∃ F : ℂ → Matrix (Fin m) (Fin m) ℂ,
    IsSol (Aw x y 0) F {w | w.re < 0} ∧
    (∀ w, F (w + 2 * Real.pi * Complex.I) = F w * diagonal fun α => ee (x α)) ∧
    (∀ w : ℂ, w.re < 0 → IsUnit (F w).det) ∧
    ∃ K : ℝ, ∀ w : ℂ, w.re < -1 → ∀ i α,
      ‖F w i α‖ ≤ K * Real.exp (w.re * (x α + if α < i then 1 else 0)) := by
  obtain ⟨Y, hYd, hY, hY0, hYu⟩ := frob0_data h
  set F : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w =>
    fr (fun α => ((x α : ℝ) : ℂ)) Y w (Complex.exp w)
  have hsol : IsSol (Aw x y 0) F {w | w.re < 0} := by
    have h1 := isSol_frob (D := {w : ℂ | w.re < 0}) isOpen_re_neg isOpen_ball
      (φ := Complex.exp) (dφ := Complex.exp) (L := id)
      (fun w _ => Complex.hasDerivAt_exp w) (fun w hw => exp_mem_ball hw)
      (fun w _ => Complex.exp_ne_zero w)
      (fun w _ => by rw [div_self (Complex.exp_ne_zero w)]; exact hasDerivAt_id w) hYd hY
    refine (h1.congr isOpen_re_neg fun w _ => fr_eq _ _ _ _ _).congr_A fun w hw => ?_
    simp only [div_self (Complex.exp_ne_zero w), one_smul, Aw, sysA, zero_add, C0f]
    rw [smul_smul, mul_inv_cancel₀ (Complex.exp_ne_zero w), one_smul]
  refine ⟨F, hsol, fun w => ?_, fun w hw => ?_, ?_⟩
  · simp only [F]
    rw [Complex.exp_periodic w, fr_add_period]
    congr 2; funext α; rw [ee]; congr 1; ring
  · obtain ⟨δ, hδ, hu⟩ := exists_det_ne_zero_near hYd hYu
    set w₀ : ℂ := ((min (Real.log δ) 0 - 1 : ℝ) : ℂ)
    have hw₀ : w₀.re < 0 := by
      simp only [w₀, Complex.ofReal_re]; linarith [min_le_right (Real.log δ) 0]
    refine hsol.isUnit_det preconnected_re_neg isOpen_re_neg (Aw0_hol_neg x y) (z₀ := w₀) hw₀
      (isUnit_det_fr (hu _ ?_)) hw
    rw [Complex.norm_exp]
    calc Real.exp w₀.re < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr (by
          simp only [w₀, Complex.ofReal_re]; linarith [min_le_left (Real.log δ) 0])
      _ = δ := Real.exp_log hδ
  · choose K hK0 hK using fun α => exists_lip_zero (hYd α) (r := Real.exp (-1))
      (Real.exp_lt_one_iff.mpr (by norm_num))
    refine ⟨∑ α, (K α + ‖Y α 0‖), fun w hw i α => ?_⟩
    have hsum : K α + ‖Y α 0‖ ≤ ∑ α, (K α + ‖Y α 0‖) :=
      Finset.single_le_sum (f := fun α => K α + ‖Y α 0‖)
        (fun α _ => add_nonneg (hK0 α) (norm_nonneg _)) (Finset.mem_univ α)
    have hξ : ‖Complex.exp w‖ ≤ Real.exp (-1) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hw.le
    have hξ1 : ‖Complex.exp w‖ ≤ 1 := hξ.trans (Real.exp_le_one_iff.mpr (by norm_num))
    have hl := norm_apply_le_of_norm_le (hK α _ hξ) i
    rw [Pi.sub_apply] at hl
    have he : ‖Complex.exp (((x α : ℝ) : ℂ) * w)‖ = Real.exp (w.re * x α) := by
      rw [Complex.norm_exp]; simp [mul_comm]
    simp only [F]
    rw [fr_apply, norm_mul, he]
    split_ifs with hαi
    · rw [hY0 α i hαi, sub_zero, Complex.norm_exp] at hl
      calc ‖Y α (Complex.exp w) i‖ * Real.exp (w.re * x α)
          ≤ (K α * Real.exp w.re) * Real.exp (w.re * x α) := by gcongr
        _ = K α * Real.exp (w.re * (x α + 1)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by gcongr; linarith [norm_nonneg (Y α 0)]
    · rw [add_zero]
      gcongr
      calc ‖Y α (Complex.exp w) i‖ ≤ ‖Y α (Complex.exp w) i - Y α 0 i‖ + ‖Y α 0 i‖ := by
            simpa using norm_add_le (Y α (Complex.exp w) i - Y α 0 i) (Y α 0 i)
        _ ≤ K α * 1 + ‖Y α 0‖ := by
            gcongr
            · exact hl.trans (mul_le_mul_of_nonneg_left hξ1 (hK0 α))
            · exact norm_le_pi_norm _ _
        _ ≤ _ := by rw [mul_one]; exact hsum

/-- the frame at `∞` -/
theorem exists_logI (h : Interlacing x y) : ∃ F : ℂ → Matrix (Fin m) (Fin m) ℂ,
    IsSol (Aw x y 0) F {w | 0 < w.re} ∧
    (∀ w, F (w + 2 * Real.pi * Complex.I) = F w * diagonal fun α => ee (y α)) ∧
    (∀ w : ℂ, 0 < w.re → IsUnit (F w).det) ∧
    ∃ K : ℝ, ∀ w : ℂ, 1 < w.re → ∀ i α,
      ‖F w i α‖ ≤ K * Real.exp (w.re * (y α - if i < α then 1 else 0)) := by
  obtain ⟨Y, hYd, hY, hY0, hYu⟩ := frobI_data h
  set F : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w =>
    fr (fun α => -((y α : ℝ) : ℂ)) Y (-w) (Complex.exp (-w))
  have hball : ∀ w : ℂ, 0 < w.re → Complex.exp (-w) ∈ ball (0 : ℂ) 1 := fun w hw =>
    exp_mem_ball (by rw [Complex.neg_re]; linarith)
  have hsol : IsSol (Aw x y 0) F {w | 0 < w.re} := by
    have h1 := isSol_frob (D := {w : ℂ | 0 < w.re}) isOpen_re_pos isOpen_ball
      (φ := fun w => Complex.exp (-w)) (dφ := fun w => -Complex.exp (-w)) (L := fun w => -w)
      (fun w _ => by simpa using (hasDerivAt_neg w).cexp) (fun w hw => hball w hw)
      (fun w _ => Complex.exp_ne_zero _)
      (fun w _ => by
        rw [neg_div, div_self (Complex.exp_ne_zero _)]; exact hasDerivAt_neg w) hYd hY
    refine (h1.congr isOpen_re_pos fun w _ => fr_eq _ _ _ _ _).congr_A fun w hw => ?_
    have h0 := Complex.exp_ne_zero w
    have h2 : Complex.exp w - 1 ≠ 0 := sub_ne_zero.mpr (exp_ne_one_of_re (ne_of_gt hw))
    have h3 : 1 - Complex.exp (-w) ≠ 0 := (norm_lt_one_ne (hball w hw)).2.1
    simp only [neg_div, div_self (Complex.exp_ne_zero _), neg_smul, one_smul, Aw, sysA, zero_add,
      CIf, neg_neg]
    rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    congr 2
    rw [Complex.exp_neg] at h3 ⊢
    field_simp
  refine ⟨F, hsol, fun w => ?_, fun w hw => ?_, ?_⟩
  · simp only [F]
    have e1 : Complex.exp (-(w + 2 * Real.pi * Complex.I)) = Complex.exp (-w) := by
      rw [neg_add, ← sub_eq_add_neg, Complex.exp_periodic.sub_eq]
    rw [e1, neg_add, fr_add_period]
    congr 2; funext α; rw [ee]; congr 1; ring
  · obtain ⟨δ, hδ, hu⟩ := exists_det_ne_zero_near hYd hYu
    set w₀ : ℂ := ((max (-Real.log δ) 0 + 1 : ℝ) : ℂ)
    have hw₀ : 0 < w₀.re := by
      simp only [w₀, Complex.ofReal_re]; linarith [le_max_right (-Real.log δ) 0]
    refine hsol.isUnit_det preconnected_re_pos isOpen_re_pos (Aw0_hol_pos x y) (z₀ := w₀) hw₀
      (isUnit_det_fr (hu _ ?_)) hw
    rw [Complex.norm_exp]
    calc Real.exp (-w₀).re < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr (by
          simp only [w₀, Complex.neg_re, Complex.ofReal_re]
          linarith [le_max_left (-Real.log δ) 0])
      _ = δ := Real.exp_log hδ
  · choose K hK0 hK using fun α => exists_lip_zero (hYd α) (r := Real.exp (-1))
      (Real.exp_lt_one_iff.mpr (by norm_num))
    refine ⟨∑ α, (K α + ‖Y α 0‖), fun w hw i α => ?_⟩
    have hsum : K α + ‖Y α 0‖ ≤ ∑ α, (K α + ‖Y α 0‖) :=
      Finset.single_le_sum (f := fun α => K α + ‖Y α 0‖)
        (fun α _ => add_nonneg (hK0 α) (norm_nonneg _)) (Finset.mem_univ α)
    have hn : ‖Complex.exp (-w)‖ = Real.exp (-w.re) := by rw [Complex.norm_exp, Complex.neg_re]
    have hξ : ‖Complex.exp (-w)‖ ≤ Real.exp (-1) := by
      rw [hn]; exact Real.exp_le_exp.mpr (by linarith)
    have hξ1 : ‖Complex.exp (-w)‖ ≤ 1 := hξ.trans (Real.exp_le_one_iff.mpr (by norm_num))
    have hl := norm_apply_le_of_norm_le (hK α _ hξ) i
    rw [Pi.sub_apply] at hl
    have he : ‖Complex.exp (-((y α : ℝ) : ℂ) * -w)‖ = Real.exp (w.re * y α) := by
      rw [neg_mul_neg, Complex.norm_exp]; simp [mul_comm]
    simp only [F]
    rw [fr_apply, norm_mul, he]
    split_ifs with hαi
    · rw [hY0 α i hαi, sub_zero, hn] at hl
      calc ‖Y α (Complex.exp (-w)) i‖ * Real.exp (w.re * y α)
          ≤ (K α * Real.exp (-w.re)) * Real.exp (w.re * y α) := by gcongr
        _ = K α * Real.exp (w.re * (y α - 1)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by gcongr; linarith [norm_nonneg (Y α 0)]
    · rw [sub_zero]
      gcongr
      calc ‖Y α (Complex.exp (-w)) i‖
          ≤ ‖Y α (Complex.exp (-w)) i - Y α 0 i‖ + ‖Y α 0 i‖ := by
            simpa using norm_add_le (Y α (Complex.exp (-w)) i - Y α 0 i) (Y α 0 i)
        _ ≤ K α * 1 + ‖Y α 0‖ := by
            gcongr
            · exact hl.trans (mul_le_mul_of_nonneg_left hξ1 (hK0 α))
            · exact norm_le_pi_norm _ _
        _ ≤ _ := by rw [mul_one]; exact hsum

/-- `e^{wB} P = P diag(e^{aw}, 1, …, 1)` -/
theorem expB_mul_Pmat (h : Interlacing x y) (hm : 0 < m) (w : ℂ) :
    expB x y w * Pmat x y hm = Pmat x y hm * diagonal fun α => Complex.exp (e1 x y hm α * w) := by
  have ha : (mass x y : ℂ) ≠ 0 := by exact_mod_cast (h.mass_pos hm).ne'
  ext i α
  have hB : (Bmat x y * Pmat x y hm) i α = e1 x y hm α * Pmat x y hm i α := by
    have := congrFun (Bmat_Pmat_col x y hm α) i
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  rw [expB, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, hB,
    mul_diagonal, smul_eq_mul]
  by_cases hα : α = ⟨0, hm⟩
  · rw [e1, if_pos hα]; field_simp; ring
  · rw [e1, if_neg hα]; simp

/-- the frame at `1` -/
theorem exists_log1 (h : Interlacing x y) (hm : 0 < m) : ∃ F W : ℂ → Matrix (Fin m) (Fin m) ℂ,
    IsSol (Aw x y 1) F {w | w.re < 0} ∧
    (∀ w, F (w + 2 * Real.pi * Complex.I) =
      F w * diagonal fun α => Complex.exp (e1 x y hm α * (2 * Real.pi * Complex.I))) ∧
    (∀ w : ℂ, w.re < 0 → IsUnit (F w).det) ∧
    (∀ w, F w = W (Complex.exp w) * expB x y w * Pmat x y hm) ∧
    (∀ i j, DifferentiableOn ℂ (fun t => W t i j) (ball 0 (Real.exp (-1)))) ∧ W 0 = 1 ∧
    ∃ K : ℝ, ∀ t : ℂ, ‖t‖ < Real.exp (-1) → ∀ i j,
      ‖W t i j - (1 : Matrix (Fin m) (Fin m) ℂ) i j‖ ≤ K * ‖t‖ := by
  obtain ⟨Y, hYd, hY, hYP⟩ := frob1_data h hm
  have hPu := isUnit_det_Pmat h hm
  have hr : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set F : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w => fr (e1 x y hm) Y w (Complex.exp w)
  set P := Pmat x y hm
  have hsol : IsSol (Aw x y 1) F {w | w.re < 0} := by
    have h1 := isSol_frob (D := {w : ℂ | w.re < 0}) isOpen_re_neg isOpen_ball
      (φ := Complex.exp) (dφ := Complex.exp) (L := id)
      (fun w _ => Complex.hasDerivAt_exp w) (fun w hw => exp_mem_ball hw)
      (fun w _ => Complex.exp_ne_zero w)
      (fun w _ => by rw [div_self (Complex.exp_ne_zero w)]; exact hasDerivAt_id w) hYd hY
    refine (h1.congr isOpen_re_neg fun w _ => fr_eq _ _ _ _ _).congr_A fun w hw => ?_
    have h0 := Complex.exp_ne_zero w
    have h2 := (one_add_exp_ne hw).1
    ext i j
    simp only [div_self h0, one_smul, Aw, sysA, C1f, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, add_sub_cancel_left]
    field_simp
    ring
  refine ⟨F, fun t => ofCols Y t * P⁻¹, hsol, fun w => ?_, fun w hw => ?_, fun w => ?_, ?_, ?_, ?_⟩
  · simp only [F]
    rw [Complex.exp_periodic w, fr_add_period]
  · obtain ⟨δ, hδ, hu⟩ := exists_det_ne_zero_near hYd (hYP ▸ hPu)
    set w₀ : ℂ := ((min (Real.log δ) 0 - 1 : ℝ) : ℂ)
    have hw₀ : w₀.re < 0 := by
      simp only [w₀, Complex.ofReal_re]; linarith [min_le_right (Real.log δ) 0]
    refine hsol.isUnit_det preconnected_re_neg isOpen_re_neg (Aw1_hol_neg x y) (z₀ := w₀) hw₀
      (isUnit_det_fr (hu _ ?_)) hw
    rw [Complex.norm_exp]
    calc Real.exp w₀.re < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr (by
          simp only [w₀, Complex.ofReal_re]; linarith [min_le_left (Real.log δ) 0])
      _ = δ := Real.exp_log hδ
  · simp only [F, fr]
    rw [Matrix.mul_assoc _ (expB x y w), expB_mul_Pmat h hm, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ hPu]
  · intro i j
    simp only [Matrix.mul_apply]
    refine DifferentiableOn.fun_sum fun k _ => DifferentiableOn.mul_const ?_ _
    exact (differentiableOn_pi.mp ((hYd k).mono (ball_subset_ball hr.le))) i
  · show ofCols Y 0 * P⁻¹ = 1
    rw [hYP, mul_nonsing_inv _ hPu]
  · choose K hK0 hK using fun α => exists_lip_zero (hYd α) hr
    refine ⟨∑ _i : Fin m, ∑ j, ∑ k, K k * ‖P⁻¹ k j‖, fun t ht i j => ?_⟩
    have e1' : (1 : Matrix (Fin m) (Fin m) ℂ) = ofCols Y 0 * P⁻¹ := by
      rw [hYP, mul_nonsing_inv _ hPu]
    show ‖(ofCols Y t * P⁻¹) i j - (1 : Matrix (Fin m) (Fin m) ℂ) i j‖ ≤ _
    rw [e1', Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    calc ‖∑ k, (ofCols Y t i k * P⁻¹ k j - ofCols Y 0 i k * P⁻¹ k j)‖
        ≤ ∑ k, ‖ofCols Y t i k * P⁻¹ k j - ofCols Y 0 i k * P⁻¹ k j‖ := norm_sum_le _ _
      _ ≤ ∑ k, K k * ‖P⁻¹ k j‖ * ‖t‖ := Finset.sum_le_sum fun k _ => by
          rw [← sub_mul, norm_mul]
          have := norm_apply_le_of_norm_le (hK k t ht.le) i
          calc _ ≤ (K k * ‖t‖) * ‖P⁻¹ k j‖ := by
                gcongr; exact this
            _ = _ := by ring
      _ = (∑ k, K k * ‖P⁻¹ k j‖) * ‖t‖ := by rw [Finset.sum_mul]
      _ ≤ _ := by
          have hnn : ∀ j' : Fin m, 0 ≤ ∑ k, K k * ‖P⁻¹ k j'‖ := fun j' =>
            Finset.sum_nonneg fun k _ => mul_nonneg (hK0 k) (norm_nonneg _)
          have b1 : ∑ k, K k * ‖P⁻¹ k j‖ ≤ ∑ j', ∑ k, K k * ‖P⁻¹ k j'‖ :=
            Finset.single_le_sum (f := fun j' => ∑ k, K k * ‖P⁻¹ k j'‖) (fun j' _ => hnn j')
              (Finset.mem_univ j)
          have b2 : ∑ j', ∑ k, K k * ‖P⁻¹ k j'‖ ≤ ∑ _i : Fin m, ∑ j', ∑ k, K k * ‖P⁻¹ k j'‖ :=
            Finset.single_le_sum (f := fun _ : Fin m => ∑ j', ∑ k, K k * ‖P⁻¹ k j'‖)
              (fun _ _ => Finset.sum_nonneg fun j' _ => hnn j') (Finset.mem_univ i)
          exact mul_le_mul_of_nonneg_right (b1.trans b2) (norm_nonneg _)

end Fuchs
