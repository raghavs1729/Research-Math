import P.Fuchs.LogFrames

/-!
# Global solution and monodromy of system (3)

`bL` is the logarithm cut along `[0, ∞)`, holomorphic on `cut = ℂ ∖ [0, ∞)`. One solution `X` on the
strip `0 < Im w < 2π` (through `w ↦ e^{w/2}` onto the upper half-plane) gives a solution
`Φ = X ∘ bL` on all of `cut`: both half-planes and the negative axis at once.

* `exists_strip`: `X = F₀` for `Re w < 0`, `X = F_∞ T` for `Re w > 0`;
* `exists_near_one`: the comparison with the frame at `1`, and the monodromy relation
  `E T = T S⁻¹ G S D`.
-/

open Matrix Metric Set

noncomputable section

namespace Fuchs

variable {m : ℕ} {x y : Fin m → ℝ}

/-- logarithm with cut `[0, ∞)` -/
def bL (z : ℂ) : ℂ := Complex.log (-z) + Real.pi * Complex.I

/-- `ℂ ∖ [0, ∞)` -/
def cut : Set ℂ := {z | -z ∈ Complex.slitPlane}

theorem isOpen_cut : IsOpen cut := Complex.isOpen_slitPlane.preimage continuous_neg

theorem mem_cut_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z ∈ cut :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using h))

theorem mem_cut_of_re_neg {z : ℂ} (h : z.re < 0) : z ∈ cut :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using h))

theorem ne_zero_of_mem_cut {z : ℂ} (h : z ∈ cut) : z ≠ 0 := fun h0 => by
  have : (-z) ≠ 0 := Complex.slitPlane_ne_zero h
  exact this (by rw [h0, neg_zero])

theorem ne_one_of_mem_cut {z : ℂ} (h : z ∈ cut) : z ≠ 1 := fun h0 => by
  rw [cut, h0] at h
  rcases Complex.mem_slitPlane_iff.mp h with h | h
  · norm_num at h
  · simp at h

theorem hasDerivAt_bL {z : ℂ} (h : z ∈ cut) : HasDerivAt bL z⁻¹ z := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.log (-z)) ((-z)⁻¹ * -1) z :=
    (Complex.hasDerivAt_log (z := -z) h).comp z (hasDerivAt_neg z)
  have h2 := h1.add_const ((Real.pi : ℂ) * Complex.I)
  rw [show (-z)⁻¹ * -1 = z⁻¹ by rw [inv_neg]; ring] at h2
  exact h2

theorem exp_bL {z : ℂ} (h : z ≠ 0) : Complex.exp (bL z) = z := by
  rw [bL, Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr h), Complex.exp_pi_mul_I]; ring

theorem bL_re (z : ℂ) : (bL z).re = Real.log ‖z‖ := by simp [bL, Complex.log_re]

theorem bL_im {z : ℂ} (h : z ∈ cut) : 0 < (bL z).im ∧ (bL z).im < 2 * Real.pi := by
  have h1 : (bL z).im = (-z).arg + Real.pi := by simp [bL, Complex.log_im]
  have h2 := Complex.neg_pi_lt_arg (-z)
  have h3 := lt_of_le_of_ne (Complex.arg_le_pi (-z)) (Complex.mem_slitPlane_iff_arg.mp h).1
  rw [h1]; constructor <;> linarith

theorem bL_of_im_pos {z : ℂ} (h : 0 < z.im) : bL z = Complex.log z := by
  apply Complex.ext
  · rw [bL_re, Complex.log_re]
  · simp [bL, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]

theorem bL_of_im_neg {z : ℂ} (h : z.im < 0) :
    bL z = Complex.log z + 2 * Real.pi * Complex.I := by
  apply Complex.ext
  · rw [bL_re]; simp [Complex.log_re]
  · simp [bL, Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]; ring

/-- the strip `0 < Im w < 2π` -/
def strip : Set ℂ := {w | 0 < w.im} ∩ {w | w.im < 2 * Real.pi}

theorem isOpen_strip : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem convex_strip : Convex ℝ strip :=
  (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)

theorem bL_mem_strip {z : ℂ} (h : z ∈ cut) : bL z ∈ strip := ⟨(bL_im h).1, (bL_im h).2⟩

theorem exp_half_im_pos {w : ℂ} (hw : w ∈ strip) : 0 < (Complex.exp (w / 2)).im := by
  have h1 : (w / 2).im = w.im / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
  have h2 : 0 < w.im := hw.1
  have h3 : w.im < 2 * Real.pi := hw.2
  rw [Complex.exp_im, h1]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem sq_eq_one_cases {a : ℂ} (h : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  have : (a - 1) * (a + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

theorem exp_ne_one_of_strip {w : ℂ} (hw : w ∈ strip) : Complex.exp w ≠ 1 := by
  intro h
  have h1 := exp_half_im_pos hw
  have h2 : Complex.exp (w / 2) ^ 2 = 1 := by
    rw [← h, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rcases sq_eq_one_cases h2 with h3 | h3 <;> rw [h3] at h1 <;> simp at h1

theorem Aw0_hol_strip (x y : Fin m → ℝ) (i j : Fin m) :
    DifferentiableOn ℂ (fun w => Aw x y 0 w i j) strip := fun w hw =>
  (Aw_differentiableAt x y i j (by rw [zero_add]; exact Complex.exp_ne_zero w)
    (by rw [zero_add]; exact exp_ne_one_of_strip hw)).differentiableWithinAt

/-- a solution on the strip with a prescribed value -/
theorem exists_isSol_strip (x y : Fin m → ℝ) {w₀ : ℂ} (hw₀ : w₀ ∈ strip)
    (X₀ : Matrix (Fin m) (Fin m) ℂ) : ∃ X, IsSol (Aw x y 0) X strip ∧ X w₀ = X₀ := by
  set A' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ => (2 * ζ) • sysA x y (ζ ^ 2)
  have hA' : ∀ i j, DifferentiableOn ℂ (fun ζ => A' ζ i j) {ζ | 0 < ζ.im} := by
    intro i j ζ hζ
    have h0 : ζ ≠ 0 := fun h => by simp [h] at hζ
    have h1 : ζ ^ 2 ≠ 1 := fun h => by
      have hζ' : 0 < ζ.im := hζ
      rcases sq_eq_one_cases h with h | h <;> rw [h] at hζ' <;> simp at hζ'
    have hsq : DifferentiableAt ℂ (fun ζ : ℂ => ζ ^ 2) ζ := by fun_prop
    have hd : DifferentiableAt ℂ (fun ζ => sysA x y (ζ ^ 2) i j) ζ :=
      DifferentiableAt.comp (g := fun z => sysA x y z i j) (f := fun ζ : ℂ => ζ ^ 2) ζ
        (sysA_differentiableAt x y i j (pow_ne_zero 2 h0) h1) hsq
    have h2 : DifferentiableAt ℂ (fun ζ : ℂ => 2 * ζ) ζ := by fun_prop
    simp only [A', Matrix.smul_apply, smul_eq_mul]
    exact (h2.mul hd).differentiableWithinAt
  obtain ⟨W, hW, hW0⟩ := exists_isSol_upper hA' (exp_half_im_pos hw₀) X₀
  refine ⟨fun w => W (Complex.exp (w / 2)), ?_, hW0⟩
  have hc := hW.comp (isOpen_lt continuous_const Complex.continuous_im) (U := strip)
    (ψ := fun w => Complex.exp (w / 2)) (dψ := fun w => Complex.exp (w / 2) * (1 / 2))
    (fun w _ => ((hasDerivAt_id w).div_const 2).cexp) (fun w hw => exp_half_im_pos hw)
  refine hc.congr_A fun w _ => ?_
  have h2 : Complex.exp (w / 2) ^ 2 = Complex.exp w := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  simp only [A', Aw, zero_add]
  rw [smul_smul, h2]
  congr 1
  rw [← h2]; ring

/-- the global solution on the strip, equal to the frame at `0` and connected to the one at `∞` -/
theorem exists_strip {F0 FI : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (h0 : IsSol (Aw x y 0) F0 {w | w.re < 0}) (hu0 : ∀ w : ℂ, w.re < 0 → IsUnit (F0 w).det)
    (hI : IsSol (Aw x y 0) FI {w | 0 < w.re}) (huI : ∀ w : ℂ, 0 < w.re → IsUnit (FI w).det) :
    ∃ (X : ℂ → Matrix (Fin m) (Fin m) ℂ) (T : Matrix (Fin m) (Fin m) ℂ),
      IsSol (Aw x y 0) X strip ∧ (∀ w ∈ strip, w.re < 0 → X w = F0 w) ∧
      (∀ w ∈ strip, 0 < w.re → X w = FI w * T) ∧ (∀ w ∈ strip, IsUnit (X w).det) ∧
      IsUnit T.det := by
  have hpi := Real.two_le_pi
  have hs : ∀ r : ℝ, (⟨r, 1⟩ : ℂ) ∈ strip := fun r =>
    ⟨show (0 : ℝ) < 1 by norm_num, show (1 : ℝ) < 2 * Real.pi by linarith⟩
  obtain ⟨X, hX, hX0⟩ := exists_isSol_strip x y (hs (-1)) (F0 ⟨-1, 1⟩)
  have hXu : ∀ w ∈ strip, IsUnit (X w).det := fun w hw =>
    hX.isUnit_det convex_strip.isPreconnected isOpen_strip (Aw0_hol_strip x y) (hs (-1))
      (by rw [hX0]; exact hu0 _ (show (-1 : ℝ) < 0 by norm_num)) hw
  have hneg : EqOn X F0 (strip ∩ {w | w.re < 0}) :=
    (hX.mono inter_subset_left).eqOn (h0.mono inter_subset_right)
      (convex_strip.inter (convex_halfSpace_re_lt _)).isPreconnected (isOpen_strip.inter isOpen_re_neg)
      (fun i j => (Aw0_hol_strip x y i j).mono inter_subset_left)
      (z₀ := ⟨-1, 1⟩) ⟨hs (-1), show (-1 : ℝ) < 0 by norm_num⟩ hX0
  have h1mem : (⟨1, 1⟩ : ℂ) ∈ strip ∩ {w | 0 < w.re} := ⟨hs 1, show (0 : ℝ) < 1 by norm_num⟩
  obtain ⟨T, hT⟩ := (hX.mono (inter_subset_left (t := {w | 0 < w.re}))).connection
    (hI.mono inter_subset_right)
    (convex_strip.inter (convex_halfSpace_re_gt _)).isPreconnected (isOpen_strip.inter isOpen_re_pos)
    (fun i j => (Aw0_hol_strip x y i j).mono inter_subset_left) h1mem (huI _ h1mem.2)
  refine ⟨X, T, hX, fun w hw hr => hneg ⟨hw, hr⟩, fun w hw hr => hT w ⟨hw, hr⟩, hXu, ?_⟩
  have := hXu _ h1mem.1
  rw [hT _ h1mem, det_mul] at this
  exact isUnit_of_mul_isUnit_right this

/-- pullback of a solution in the chart `z = c + e^w` along a branch of the logarithm -/
theorem isSol_chart {F : ℂ → Matrix (Fin m) (Fin m) ℂ} {c : ℂ} {V U : Set ℂ} {L : ℂ → ℂ}
    (hF : IsSol (Aw x y c) F V) (hV : IsOpen V)
    (hL : ∀ z ∈ U, HasDerivAt L (z - c)⁻¹ (z - c)) (hLe : ∀ z ∈ U, Complex.exp (L (z - c)) = z - c)
    (h0 : ∀ z ∈ U, z - c ≠ 0) (hm : ∀ z ∈ U, L (z - c) ∈ V) :
    IsSol (sysA x y) (fun z => F (L (z - c))) U := by
  have hc := hF.comp hV (ψ := fun z => L (z - c)) (dψ := fun z => (z - c)⁻¹)
    (fun z hz => by
      have : HasDerivAt (fun z => L (z - c)) ((z - c)⁻¹ * 1) z :=
        (hL z hz).comp z ((hasDerivAt_id z).sub_const c)
      rwa [mul_one] at this) hm
  refine hc.congr_A fun z hz => ?_
  simp only [Aw]
  rw [hLe z hz, smul_smul, inv_mul_cancel₀ (h0 z hz), one_smul]
  congr 1; ring

theorem isSol_Phi {X : ℂ → Matrix (Fin m) (Fin m) ℂ} (hX : IsSol (Aw x y 0) X strip) :
    IsSol (sysA x y) (fun z => X (bL z)) cut := by
  have := isSol_chart (U := cut) (L := bL) hX isOpen_strip
    (fun z hz => by rw [sub_zero]; exact hasDerivAt_bL hz)
    (fun z hz => by rw [sub_zero]; exact exp_bL (ne_zero_of_mem_cut hz))
    (fun z hz => by rw [sub_zero]; exact ne_zero_of_mem_cut hz)
    (fun z hz => by rw [sub_zero]; exact bL_mem_strip hz)
  simpa only [sub_zero] using this

theorem log_re_neg {z : ℂ} (h0 : z ≠ 0) (h : ‖z‖ < 1) : Real.log ‖z‖ < 0 :=
  Real.log_neg (norm_pos_iff.mpr h0) h

/-- comparison with the frame at `1` and the monodromy relation -/
theorem exists_near_one {F0 FI F1 X : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {T D E G : Matrix (Fin m) (Fin m) ℂ}
    (h0 : IsSol (Aw x y 0) F0 {w | w.re < 0})
    (hI : IsSol (Aw x y 0) FI {w | 0 < w.re}) (huI : ∀ w : ℂ, 0 < w.re → IsUnit (FI w).det)
    (h1 : IsSol (Aw x y 1) F1 {w | w.re < 0}) (hu1 : ∀ w : ℂ, w.re < 0 → IsUnit (F1 w).det)
    (hD : ∀ w, F0 (w + 2 * Real.pi * Complex.I) = F0 w * D)
    (hE : ∀ w, FI (w + 2 * Real.pi * Complex.I) = FI w * E)
    (hG : ∀ w, F1 (w + 2 * Real.pi * Complex.I) = F1 w * G)
    (hX : IsSol (Aw x y 0) X strip) (hX0 : ∀ w ∈ strip, w.re < 0 → X w = F0 w)
    (hXI : ∀ w ∈ strip, 0 < w.re → X w = FI w * T) (hXu : ∀ w ∈ strip, IsUnit (X w).det) :
    ∃ S : Matrix (Fin m) (Fin m) ℂ, IsUnit S.det ∧
      (∀ z ∈ ball (1 : ℂ) 1, 0 < z.im → X (bL z) = F1 (bL (z - 1)) * S) ∧
      (∀ z ∈ ball (1 : ℂ) 1, z.im < 0 → X (bL z) = F1 (bL (z - 1)) * (S * D)) ∧
      (∀ z ∈ ball (0 : ℂ) 1 ∩ ball 1 1, F0 (Complex.log z) = F1 (bL (z - 1)) * S) ∧
      (∀ z ∈ ball (1 : ℂ) 1 ∩ {z | 1 < z.re}, FI (Complex.log z) * T =
        F1 (Complex.log (z - 1)) * S) ∧
      E * T = T * (S⁻¹ * G * S * D) := by
  have hΦ := isSol_Phi hX
  -- the four local solutions
  have hK1 : IsSol (sysA x y) (fun z => F1 (bL (z - 1))) (ball 1 1 ∩ {z | z - 1 ∈ cut}) :=
    isSol_chart h1 isOpen_re_neg (fun z hz => hasDerivAt_bL hz.2)
      (fun z hz => exp_bL (ne_zero_of_mem_cut hz.2)) (fun z hz => ne_zero_of_mem_cut hz.2)
      (fun z hz => by
        show (bL (z - 1)).re < 0
        rw [bL_re]; exact log_re_neg (ne_zero_of_mem_cut hz.2) (mem_ball_iff_norm.mp hz.1))
  have hK2 : IsSol (sysA x y) (fun z => F1 (Complex.log (z - 1))) (ball 1 1 ∩ {z | 1 < z.re}) := by
    have hsl : ∀ z ∈ ball (1 : ℂ) 1 ∩ {z | 1 < z.re}, z - 1 ∈ Complex.slitPlane := fun z hz =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (by
        have : 1 < z.re := hz.2
        simp only [Complex.sub_re, Complex.one_re]; linarith))
    exact isSol_chart h1 isOpen_re_neg (fun z hz => Complex.hasDerivAt_log (hsl z hz))
      (fun z hz => Complex.exp_log (Complex.slitPlane_ne_zero (hsl z hz)))
      (fun z hz => Complex.slitPlane_ne_zero (hsl z hz))
      (fun z hz => by
        show (Complex.log (z - 1)).re < 0
        rw [Complex.log_re]
        exact log_re_neg (Complex.slitPlane_ne_zero (hsl z hz)) (mem_ball_iff_norm.mp hz.1))
  have hre1 : ∀ z ∈ ball (1 : ℂ) 1, 0 < z.re := fun z hz => by
    have h := (Complex.abs_re_le_norm (z - 1)).trans_lt (mem_ball_iff_norm.mp hz)
    rw [abs_lt, Complex.sub_re, Complex.one_re] at h; linarith [h.1]
  have hre0 : ∀ z ∈ ball (0 : ℂ) 1, z.re < 1 := fun z hz => by
    have h := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz); exact h
  have hN0 : IsSol (sysA x y) (fun z => F0 (Complex.log z)) (ball 0 1 ∩ ball 1 1) := by
    have hsl : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball 1 1, z ∈ Complex.slitPlane := fun z hz =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (hre1 z hz.2))
    have := isSol_chart (U := ball (0 : ℂ) 1 ∩ ball 1 1) (L := Complex.log) h0 isOpen_re_neg
      (fun z hz => by rw [sub_zero]; exact Complex.hasDerivAt_log (hsl z hz))
      (fun z hz => by rw [sub_zero]; exact Complex.exp_log (Complex.slitPlane_ne_zero (hsl z hz)))
      (fun z hz => by rw [sub_zero]; exact Complex.slitPlane_ne_zero (hsl z hz))
      (fun z hz => by
        rw [sub_zero]
        show (Complex.log z).re < 0
        rw [Complex.log_re]
        exact log_re_neg (Complex.slitPlane_ne_zero (hsl z hz)) (mem_ball_zero_iff.mp hz.1))
    simpa only [sub_zero] using this
  have hnorm1 : ∀ z : ℂ, 1 < z.re → 0 < Real.log ‖z‖ := fun z hz =>
    Real.log_pos (hz.trans_le (Complex.re_le_norm z))
  have hNI : IsSol (sysA x y) (fun z => FI (Complex.log z)) (ball 1 1 ∩ {z | 1 < z.re}) := by
    have hsl : ∀ z ∈ ball (1 : ℂ) 1 ∩ {z | 1 < z.re}, z ∈ Complex.slitPlane := fun z hz =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (hre1 z hz.1))
    have := isSol_chart (U := ball (1 : ℂ) 1 ∩ {z | 1 < z.re}) (L := Complex.log) hI isOpen_re_pos
      (fun z hz => by rw [sub_zero]; exact Complex.hasDerivAt_log (hsl z hz))
      (fun z hz => by rw [sub_zero]; exact Complex.exp_log (Complex.slitPlane_ne_zero (hsl z hz)))
      (fun z hz => by rw [sub_zero]; exact Complex.slitPlane_ne_zero (hsl z hz))
      (fun z hz => by
        rw [sub_zero]
        show 0 < (Complex.log z).re
        rw [Complex.log_re]; exact hnorm1 z hz.2)
    simpa only [sub_zero] using this
  -- open and convex sets
  have hoP : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hoM : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hoR : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hAhol : ∀ (U : Set ℂ), (∀ z ∈ U, z ≠ 0 ∧ z ≠ 1) → ∀ i j,
      DifferentiableOn ℂ (fun z => sysA x y z i j) U := fun U hU i j z hz =>
    (sysA_differentiableAt x y i j (hU z hz).1 (hU z hz).2).differentiableWithinAt
  have hcutim : ∀ z : ℂ, z.im ≠ 0 → z - 1 ∈ cut := fun z hz => mem_cut_of_im_ne (by simpa using hz)
  have hbLneg : ∀ z ∈ ball (1 : ℂ) 1, z - 1 ∈ cut → (bL (z - 1)).re < 0 := fun z hz hc => by
    rw [bL_re]; exact log_re_neg (ne_zero_of_mem_cut hc) (mem_ball_iff_norm.mp hz)
  -- four sample points
  have hball : ∀ r s : ℝ, r ^ 2 + s ^ 2 < 1 → ‖(⟨r, s⟩ : ℂ)‖ < 1 := fun r s h => by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]; nlinarith
  have hb1 : ∀ r s : ℝ, (r - 1) ^ 2 + s ^ 2 < 1 → (⟨r, s⟩ : ℂ) ∈ ball (1 : ℂ) 1 := fun r s h => by
    rw [mem_ball_iff_norm]
    have : (⟨r, s⟩ : ℂ) - 1 = ⟨r - 1, s⟩ := by apply Complex.ext <;> simp
    rw [this]; exact hball _ _ h
  have hb0 : ∀ r s : ℝ, r ^ 2 + s ^ 2 < 1 → (⟨r, s⟩ : ℂ) ∈ ball (0 : ℂ) 1 := fun r s h => by
    rw [mem_ball_zero_iff]; exact hball _ _ h
  set z₀ : ℂ := ⟨1 / 2, 1 / 4⟩
  set z₁ : ℂ := ⟨1 / 2, -1 / 4⟩
  set z₂ : ℂ := ⟨3 / 2, 1 / 4⟩
  set z₃ : ℂ := ⟨3 / 2, -1 / 4⟩
  have i0 : 0 < z₀.im := by norm_num [z₀]
  have i1 : z₁.im < 0 := by norm_num [z₁]
  have i2 : 0 < z₂.im := by norm_num [z₂]
  have i3 : z₃.im < 0 := by norm_num [z₃]
  have m0 : z₀ ∈ ball (0 : ℂ) 1 ∩ ball 1 1 := ⟨hb0 _ _ (by norm_num), hb1 _ _ (by norm_num)⟩
  have m1 : z₁ ∈ ball (0 : ℂ) 1 ∩ ball 1 1 := ⟨hb0 _ _ (by norm_num), hb1 _ _ (by norm_num)⟩
  have m2 : z₂ ∈ ball (1 : ℂ) 1 ∩ {z | 1 < z.re} :=
    ⟨hb1 _ _ (by norm_num), show (1 : ℝ) < 3 / 2 by norm_num⟩
  have m3 : z₃ ∈ ball (1 : ℂ) 1 ∩ {z | 1 < z.re} :=
    ⟨hb1 _ _ (by norm_num), show (1 : ℝ) < 3 / 2 by norm_num⟩
  -- `S` from the upper half of the disc at `1`
  have hU1 : ∀ z ∈ ball (1 : ℂ) 1 ∩ {z | 0 < z.im}, z ≠ 0 ∧ z ≠ 1 := fun z hz => by
    have hc := mem_cut_of_im_ne (ne_of_gt hz.2)
    exact ⟨ne_zero_of_mem_cut hc, ne_one_of_mem_cut hc⟩
  have hU2 : ∀ z ∈ ball (1 : ℂ) 1 ∩ {z | z.im < 0}, z ≠ 0 ∧ z ≠ 1 := fun z hz => by
    have hc := mem_cut_of_im_ne (ne_of_lt hz.2)
    exact ⟨ne_zero_of_mem_cut hc, ne_one_of_mem_cut hc⟩
  obtain ⟨S, hS⟩ := (hΦ.mono (V := ball (1 : ℂ) 1 ∩ {z | 0 < z.im})
      fun z hz => mem_cut_of_im_ne (ne_of_gt hz.2)).connection
    (hK1.mono (V := ball (1 : ℂ) 1 ∩ {z | 0 < z.im}) fun z hz => ⟨hz.1, hcutim z (ne_of_gt hz.2)⟩)
    ((convex_ball _ _).inter (convex_halfSpace_im_gt _)).isPreconnected (isOpen_ball.inter hoP)
    (hAhol _ hU1) (z₀ := z₀) ⟨m0.2, i0⟩ (hu1 _ (hbLneg _ m0.2 (hcutim _ (ne_of_gt i0))))
  have hSu : IsUnit S.det := by
    have := hXu _ (bL_mem_strip (mem_cut_of_im_ne (ne_of_gt i0)))
    rw [show X (bL z₀) = _ from hS z₀ ⟨m0.2, i0⟩, det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  have hX0' : ∀ z : ℂ, z.im ≠ 0 → ‖z‖ < 1 → X (bL z) = F0 (bL z) := fun z hz hn => by
    have hc := mem_cut_of_im_ne hz
    exact hX0 _ (bL_mem_strip hc) (by rw [bL_re]; exact log_re_neg (ne_zero_of_mem_cut hc) hn)
  have hXI' : ∀ z : ℂ, z.im ≠ 0 → 1 < z.re → X (bL z) = FI (bL z) * T := fun z hz hn =>
    hXI _ (bL_mem_strip (mem_cut_of_im_ne hz)) (by rw [bL_re]; exact hnorm1 z hn)
  -- across `(0, 1)`
  have hLcut : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball 1 1, z - 1 ∈ cut := fun z hz =>
    mem_cut_of_re_neg (by rw [Complex.sub_re, Complex.one_re]; linarith [hre0 z hz.1])
  have hoL : IsOpen (ball (0 : ℂ) 1 ∩ ball (1 : ℂ) 1) := isOpen_ball.inter isOpen_ball
  have hlens := hN0.eqOn ((hK1.mono (V := ball (0 : ℂ) 1 ∩ ball 1 1)
    fun z hz => ⟨hz.2, hLcut z hz⟩).mul_const hoL S)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hoL
    (hAhol _ fun z hz => ⟨fun h => by have := hre1 z hz.2; simp [h] at this,
      fun h => by have := hre0 z hz.1; simp [h] at this⟩) m0 (by
      show F0 (Complex.log z₀) = F1 (bL (z₀ - 1)) * S
      rw [← hS z₀ ⟨m0.2, i0⟩, hX0' z₀ (ne_of_gt i0) (mem_ball_zero_iff.mp m0.1), bL_of_im_pos i0])
  -- lower half of the disc at `1`
  have hlow := (hΦ.mono (V := ball (1 : ℂ) 1 ∩ {z | z.im < 0})
      fun z hz => mem_cut_of_im_ne (ne_of_lt hz.2)).eqOn
    ((hK1.mono (V := ball (1 : ℂ) 1 ∩ {z | z.im < 0})
      fun z hz => ⟨hz.1, hcutim z (ne_of_lt hz.2)⟩).mul_const (isOpen_ball.inter hoM)
      (S * D))
    ((convex_ball _ _).inter (convex_halfSpace_im_lt _)).isPreconnected (isOpen_ball.inter hoM)
    (hAhol _ hU2) (z₀ := z₁) ⟨m1.2, i1⟩ (by
      show X (bL z₁) = F1 (bL (z₁ - 1)) * (S * D)
      have h := hlens m1
      simp only at h
      rw [← Matrix.mul_assoc, ← h, hX0' z₁ (ne_of_lt i1) (mem_ball_zero_iff.mp m1.1),
        bL_of_im_neg i1, hD])
  -- across `(1, 2)`
  have hoB : IsOpen (ball (1 : ℂ) 1 ∩ {z | 1 < z.re}) := isOpen_ball.inter hoR
  have hright := (hNI.mul_const hoB T).eqOn (hK2.mul_const hoB S)
    ((convex_ball _ _).inter (convex_halfSpace_re_gt _)).isPreconnected hoB
    (hAhol _ fun z hz => by
      have h : 1 < z.re := hz.2
      exact ⟨fun h' => by rw [h'] at h; simp at h; linarith, fun h' => by rw [h'] at h; simp at h⟩)
    m2 (by
      show FI (Complex.log z₂) * T = F1 (Complex.log (z₂ - 1)) * S
      rw [← bL_of_im_pos i2, ← hXI' z₂ (ne_of_gt i2) m2.2,
        ← bL_of_im_pos (z := z₂ - 1) (by simpa using i2)]
      exact hS z₂ ⟨m2.1, i2⟩)
  refine ⟨S, hSu, fun z hz hi => hS z ⟨hz, hi⟩, fun z hz hi => hlow ⟨hz, hi⟩, fun z hz => hlens hz,
    fun z hz => hright hz, ?_⟩
  -- the relation, at `z₃`
  have r1 : X (bL z₃) = FI (Complex.log z₃) * (E * T) := by
    rw [hXI' z₃ (ne_of_lt i3) m3.2, bL_of_im_neg i3, hE, Matrix.mul_assoc]
  have r2 : X (bL z₃) = F1 (Complex.log (z₃ - 1)) * (G * (S * D)) := by
    have h : X (bL z₃) = F1 (bL (z₃ - 1)) * (S * D) := hlow ⟨m3.1, i3⟩
    rw [h, bL_of_im_neg (z := z₃ - 1) (by simpa using i3), hG, Matrix.mul_assoc]
  have r3 : FI (Complex.log z₃) * T = F1 (Complex.log (z₃ - 1)) * S := hright m3
  have r4 : F1 (Complex.log (z₃ - 1)) = FI (Complex.log z₃) * (T * S⁻¹) := by
    rw [← Matrix.mul_assoc, r3, mul_nonsing_inv_cancel_right _ _ hSu]
  have hu := huI (Complex.log z₃) (by rw [Complex.log_re]; exact hnorm1 _ m3.2)
  have r5 : FI (Complex.log z₃) * (E * T) =
      FI (Complex.log z₃) * (T * (S⁻¹ * G * S * D)) := by
    rw [← r1, r2, r4]; simp only [Matrix.mul_assoc]
  have := congrArg (fun M => (FI (Complex.log z₃))⁻¹ * M) r5
  simpa only [nonsing_inv_mul_cancel_left _ _ hu] using this

end Fuchs
