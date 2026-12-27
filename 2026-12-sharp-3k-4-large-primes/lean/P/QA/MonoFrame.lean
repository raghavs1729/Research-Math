import P.Fuchs.UnitaryTest

/-!
# QA/MonoFrame — the unitary frame with its monodromy matrices (w3-mono.tex `lem:w3-pair`; Q5, Q9)

`Fuchs.UnitaryFrame` records only that the gluing matrices across the real axis are unitary. Here the same
construction (`Fuchs.exists_unitaryFrame`) is repeated keeping their values: with `D = diag e^{2πi x_l}`
(`Dm`) and `R = I + (e^{2πia} − 1) s sᵀ`, `s_l = √λ_l` (`Rm`, `sv`), the branch below the real axis is the local
frame across `s ∈ ℝ` times `1` (`s < 0`), `D` (`0 < s < 1`), `R D` (`1 < s`). Also recorded: the branch above the
axis near `1` is exactly `W(t) t^B C₁` (`at1p`), and `⟨s, ξ⟩ = 0 ⇒ u(C₁ ξ) = 0` (`C1_cov`; the last assertion of
`lem:w3-pair`).
-/

open Matrix Metric Set

noncomputable section

set_option linter.deprecated false

namespace Fuchs

variable {m : ℕ} {x y : Fin m → ℝ}

/-- `s_l = √λ_l` -/
def sv (x y : Fin m → ℝ) : Fin m → ℂ := fun i => ((Real.sqrt (weight x y i) : ℝ) : ℂ)

/-- the monodromy at `0` -/
def Dm (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ := diagonal fun i => ee (x i)

/-- the monodromy at `1` -/
def Rm (x y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  1 + (ee (mass x y) - 1) • vecMulVec (sv x y) (sv x y)

theorem model_eq : model x y = Dm x * Rm x y := rfl

theorem Rm_mem_unitaryGroup (h : Interlacing x y) : Rm x y ∈ unitaryGroup (Fin m) ℂ := by
  have h1 : Rm x y = star (Dm x) * model x y := by
    rw [model_eq, ← Matrix.mul_assoc, show star (Dm x) * Dm x = 1 from
      mem_unitaryGroup_iff'.mp (diagonal_mem_unitaryGroup x), Matrix.one_mul]
  rw [h1]
  exact mul_mem (Unitary.star_mem (diagonal_mem_unitaryGroup x)) (model_mem_unitaryGroup h)

/-- a unitary frame with explicit monodromy -/
structure MonoFrame (x y : Fin m → ℝ) extends UnitaryFrame x y where
  below_neg : ∀ s : ℝ, s < 0 → ∀ z ∈ ball (s : ℂ) (rad s), z.im < 0 → Ψm z = Θ s z
  below_mid : ∀ s : ℝ, 0 < s → s < 1 → ∀ z ∈ ball (s : ℂ) (rad s), z.im < 0 → Ψm z = Θ s z * Dm x
  below_pos : ∀ s : ℝ, 1 < s → ∀ z ∈ ball (s : ℂ) (rad s), z.im < 0 →
    Ψm z = Θ s z * (Rm x y * Dm x)
  at1p : ∀ z : ℂ, 0 < z.im → ‖z - 1‖ < Real.exp c1 →
    Ψp z = W1 (z - 1) * expB x y (bL (z - 1)) * C1
  C1_cov : ∀ ξ : Fin m → ℂ, sv x y ⬝ᵥ ξ = 0 → ∑ i, (C1 *ᵥ ξ) i = 0
  C1_line : ∃ c : ℂ, C1 *ᵥ sv x y = c • widths x y

/-- `exists_unitarizer` with the values of the conjugated matrices -/
theorem exists_unitarizer_eq (h : Interlacing x y) (hm : 0 < m) {S T : Matrix (Fin m) (Fin m) ℂ}
    (hS : IsUnit S.det) (hT : IsUnit T.det)
    (hrel : (diagonal fun α => ee (y α)) * T = T * (S⁻¹ *
      (diagonal fun α => Complex.exp (e1 x y hm α * (2 * Real.pi * Complex.I))) * S *
        diagonal fun α => ee (x α))) :
    ∃ Λ : Matrix (Fin m) (Fin m) ℂ, IsUnit Λ.det ∧ Λ⁻¹ * Dm x * Λ = Dm x ∧
      Λ⁻¹ * (S⁻¹ * (diagonal fun α => Complex.exp (e1 x y hm α * (2 * Real.pi * Complex.I))) *
        S) * Λ = Rm x y := by
  set D : Matrix (Fin m) (Fin m) ℂ := diagonal fun α => ee (x α)
  set E : Matrix (Fin m) (Fin m) ℂ := diagonal fun α => ee (y α)
  set G : Matrix (Fin m) (Fin m) ℂ :=
    diagonal fun α => Complex.exp (e1 x y hm α * (2 * Real.pi * Complex.I))
  set R := S⁻¹ * G * S
  set o : Fin m := ⟨0, hm⟩
  set c := Complex.exp ((mass x y : ℂ) * (2 * Real.pi * Complex.I)) - 1
  have hG : G = 1 + vecMulVec (Pi.single o c) (Pi.single o 1) := by
    ext i j
    simp only [G, diagonal_apply, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply,
      Pi.single_apply, e1]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = o
      · simp [hi, o, c]
      · have hi' : i ≠ ⟨0, hm⟩ := hi
        simp [hi, hi']
    · by_cases hi : i = o
      · have hj : j ≠ o := fun hj => hij (hi.trans hj.symm)
        simp [hij, hj]
      · simp [hij, hi]
  have hR : R = 1 + vecMulVec (S⁻¹ *ᵥ Pi.single o c) (Pi.single o 1 ᵥ* S) := by
    simp only [R]
    rw [hG, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, nonsing_inv_mul _ hS,
      mul_vecMulVec, vecMulVec_mul]
  have hchar : (D * R).charpoly = ∏ j, (Polynomial.X - Polynomial.C (ee (y j))) := by
    rw [Matrix.charpoly_mul_comm]
    have h1 : R * D = T⁻¹ * (E * T) := by rw [hrel, nonsing_inv_mul_cancel_left _ _ hT]
    rw [h1, Matrix.charpoly_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hT, Matrix.mul_one]
    exact charpoly_diagonal _
  obtain ⟨d, hd, hconj⟩ := exists_diagonal_conj_model h (hR ▸ hchar)
  have hΛ : IsUnit (diagonal d).det := isUnit_det_diagonal hd
  have hinv : (diagonal d)⁻¹ = diagonal fun i => (d i)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hd i)
  have hDg : (diagonal d)⁻¹ * Dm x * diagonal d = Dm x := by
    rw [hinv, Dm, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; have := hd i; field_simp
  have hDu : IsUnit (Dm x).det := isUnit_det_diagonal fun i => Complex.exp_ne_zero _
  refine ⟨diagonal d, hΛ, hDg, ?_⟩
  have h1 : (diagonal d)⁻¹ * (Dm x * R) * diagonal d = Dm x * Rm x y := by
    rw [← model_eq, ← hconj, hinv]
    show _ * (Dm x * R) * _ = _ * (Dm x * _) * _
    rw [hR]
  have h2 : Dm x * ((diagonal d)⁻¹ * R * diagonal d) = Dm x * Rm x y := by
    rw [← h1]
    calc Dm x * ((diagonal d)⁻¹ * R * diagonal d)
        = ((diagonal d)⁻¹ * Dm x * diagonal d) * ((diagonal d)⁻¹ * R * diagonal d) := by rw [hDg]
      _ = _ := by simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hΛ]
  have h3 := congrArg (fun M => (Dm x)⁻¹ * M) h2
  simpa only [nonsing_inv_mul_cancel_left _ _ hDu] using h3

theorem sum_Pmat (hm : 0 < m) (α : Fin m) : ∑ i, Pmat x y hm i α = e1 x y hm α := by
  by_cases hα : α = ⟨0, hm⟩
  · simp [Pmat, e1, hα, sum_widths]
  · simp [Pmat, e1, hα, Finset.sum_sub_distrib]

theorem C1_cov_aux (h : Interlacing x y) (hm : 0 < m) (S : Matrix (Fin m) (Fin m) ℂ) (hS : IsUnit S.det)
    (hR : S⁻¹ * (diagonal fun α => Complex.exp (e1 x y hm α * (2 * Real.pi * Complex.I))) * S =
      Rm x y) (ξ : Fin m → ℂ) (hξ : sv x y ⬝ᵥ ξ = 0) :
    ∑ i, ((Pmat x y hm * S) *ᵥ ξ) i = 0 := by
  set o : Fin m := ⟨0, hm⟩
  -- `R ξ = ξ`, so `G (S ξ) = S ξ`
  have h1 : Rm x y *ᵥ ξ = ξ := by
    rw [Rm, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hξ]
    simp
  have h2 : (diagonal fun α => Complex.exp (e1 x y hm α * (2 * Real.pi * Complex.I))) *ᵥ (S *ᵥ ξ) =
      S *ᵥ ξ := by
    have : S *ᵥ (Rm x y *ᵥ ξ) = S *ᵥ ξ := by rw [h1]
    rw [← hR] at this
    simp only [mulVec_mulVec, Matrix.mul_assoc] at this ⊢
    rwa [mul_nonsing_inv_cancel_left _ _ hS] at this
  have h3 : (S *ᵥ ξ) o = 0 := by
    have h4 := congrFun h2 o
    rw [mulVec_diagonal] at h4
    have h5 : Complex.exp (e1 x y hm o * (2 * Real.pi * Complex.I)) ≠ 1 := by
      have h6 := h.ee_mass_ne_one hm
      rw [ee] at h6
      convert h6 using 2
      simp [e1, o]; ring
    have h7 : (Complex.exp (e1 x y hm o * (2 * Real.pi * Complex.I)) - 1) * (S *ᵥ ξ) o = 0 := by
      linear_combination h4
    exact (mul_eq_zero.mp h7).resolve_left (sub_ne_zero.mpr h5)
  rw [← mulVec_mulVec]
  simp only [mulVec, dotProduct] at h3 ⊢
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_Pmat]
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases hα : α = o
  · rw [hα, h3, mul_zero]
  · have : α ≠ ⟨0, hm⟩ := hα
    rw [e1, if_neg this, zero_mul]

theorem C1_line_aux (h : Interlacing x y) (hm : 0 < m) (S : Matrix (Fin m) (Fin m) ℂ) (hS : IsUnit S.det)
    (hR : S⁻¹ * (diagonal fun α => Complex.exp (e1 x y hm α * (2 * Real.pi * Complex.I))) * S =
      Rm x y) : ∃ c : ℂ, (Pmat x y hm * S) *ᵥ sv x y = c • widths x y := by
  set o : Fin m := ⟨0, hm⟩
  set ω := ee (mass x y)
  have hω : ω ≠ 1 := h.ee_mass_ne_one hm
  have hss : sv x y ⬝ᵥ sv x y = 1 := by
    simp only [sv, dotProduct, ← Complex.ofReal_mul, Real.mul_self_sqrt (h.weight_pos _).le]
    exact_mod_cast h.sum_weight hm
  have h1 : Rm x y *ᵥ sv x y = ω • sv x y := by
    rw [Rm, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hss]
    ext i; simp [ω]; ring
  have h2 : (diagonal fun α => Complex.exp (e1 x y hm α * (2 * Real.pi * Complex.I))) *ᵥ (S *ᵥ sv x y) =
      ω • (S *ᵥ sv x y) := by
    have : S *ᵥ (Rm x y *ᵥ sv x y) = ω • (S *ᵥ sv x y) := by rw [h1, mulVec_smul]
    rw [← hR] at this
    simp only [mulVec_mulVec, Matrix.mul_assoc] at this ⊢
    rwa [mul_nonsing_inv_cancel_left _ _ hS] at this
  have h3 : ∀ α, α ≠ o → (S *ᵥ sv x y) α = 0 := by
    intro α hα
    have h4 := congrFun h2 α
    have hα' : α ≠ ⟨0, hm⟩ := hα
    rw [mulVec_diagonal, e1, if_neg hα', Pi.smul_apply, smul_eq_mul] at h4
    have h5 : (ω - 1) * (S *ᵥ sv x y) α = 0 := by
      rw [zero_mul, Complex.exp_zero] at h4; linear_combination -h4
    exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hω)
  refine ⟨(S *ᵥ sv x y) o, ?_⟩
  rw [← mulVec_mulVec]
  ext i
  rw [mulVec, dotProduct, Finset.sum_eq_single o (fun α _ hα => by rw [h3 α hα, mul_zero]) (by simp)]
  simp [Pmat, o, mul_comm]

theorem conj_swap {Λ M N : Matrix (Fin m) (Fin m) ℂ} (hΛ : IsUnit Λ.det) (h : Λ⁻¹ * M * Λ = N) :
    M * Λ = Λ * N := by
  rw [← h]; simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hΛ]

/-- system (3) has a frame with explicit monodromy (the construction is that of `exists_unitaryFrame`). -/
theorem exists_monoFrame (h : Interlacing x y) (hm : 0 < m) : Nonempty (MonoFrame x y) := by
  obtain ⟨F0, h0, hD, hu0, hg0⟩ := exists_log0 h
  obtain ⟨FI, hI, hE, huI, hgI⟩ := exists_logI h
  obtain ⟨F1, W, h1, hG, hu1, hW, hWh, hW0, hWl⟩ := exists_log1 h hm
  obtain ⟨X, T, hX, hX0, hXI, hXu, hTu⟩ := exists_strip h0 hu0 hI huI
  obtain ⟨S, hSu, n1, n2, n3, n4, hrel⟩ :=
    exists_near_one h0 hI huI h1 hu1 hD hE hG hX hX0 hXI hXu
  obtain ⟨Λ, hΛ, eD, eR⟩ := exists_unitarizer_eq h hm hSu hTu hrel
  have gD : Good Λ (Dm x) := by rw [Good, eD]; exact diagonal_mem_unitaryGroup x
  have gR : Good Λ (S⁻¹ * (diagonal fun α => Complex.exp (e1 x y hm α * (2 * Real.pi * Complex.I))) * S) := by
    rw [Good, eR]; exact Rm_mem_unitaryGroup h
  set D : Matrix (Fin m) (Fin m) ℂ := diagonal fun α => ee (x α)
  set E : Matrix (Fin m) (Fin m) ℂ := diagonal fun α => ee (y α)
  set G : Matrix (Fin m) (Fin m) ℂ :=
    diagonal fun α => Complex.exp (e1 x y hm α * (2 * Real.pi * Complex.I))
  set R := S⁻¹ * G * S
  have uD : IsUnit D.det := isUnit_det_diagonal fun i => Complex.exp_ne_zero _
  have uE : IsUnit E.det := isUnit_det_diagonal fun i => Complex.exp_ne_zero _
  have uG : IsUnit G.det := isUnit_det_diagonal fun i => Complex.exp_ne_zero _
  have uR : IsUnit R.det := by
    simp only [R, det_mul]; exact ((isUnit_nonsing_inv_det _ hSu).mul uG).mul hSu
  have uRD : IsUnit (R * D).det := by rw [det_mul]; exact uR.mul uD
  have gRD : Good Λ (R * D) := gR.mul hΛ gD
  have hGS : G * S = S * R := by
    simp only [R, ← Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.one_mul]
  -- shifts of the three frames
  have s0 : ∀ {w L : ℂ}, Complex.exp L = Complex.exp w → ∃ M, Good Λ M ∧ F0 L = F0 w * 1 * M :=
    fun {w L} e => by
      simpa only [Matrix.mul_one] using
        shift_good (S := 1) hΛ uD uD hD (by rw [Matrix.mul_one, Matrix.one_mul]) gD e
  have sI : ∀ {w L : ℂ}, Complex.exp L = Complex.exp w → ∃ M, Good Λ M ∧ FI L * T = FI w * T * M :=
    fun e => shift_good hΛ uE uRD hE hrel gRD e
  have s1 : ∀ {w L : ℂ}, Complex.exp L = Complex.exp w → ∃ M, Good Λ M ∧ F1 L * S = F1 w * S * M :=
    fun e => shift_good hΛ uG uR hG hGS gR e
  have hΦ := isSol_Phi hX
  -- `Φ` in terms of the frames at `0` and `∞`
  have p0 : ∀ z ∈ cut, ‖z‖ < 1 → X (bL z) = F0 (bL z) := fun z hz hn =>
    hX0 _ (bL_mem_strip hz) (by rw [bL_re]; exact log_re_neg (ne_zero_of_mem_cut hz) hn)
  have pI : ∀ z ∈ cut, 1 < ‖z‖ → X (bL z) = FI (bL z) * T := fun z hz hn =>
    hXI _ (bL_mem_strip hz) (by rw [bL_re]; exact Real.log_pos hn)
  have hcim : ∀ {z : ℂ}, z.im ≠ 0 → z ∈ cut := fun hz => mem_cut_of_im_ne hz
  set Φ : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z => X (bL z) * Λ
  set Θ : ℝ → ℂ → Matrix (Fin m) (Fin m) ℂ := fun s z =>
    if s < 0 then X (bL z) * Λ else if s < 1 then F0 (Complex.log z) * Λ
      else FI (Complex.log z) * T * Λ
  set rad : ℝ → ℝ := fun s => if s < 0 then -s else if s < 1 then min s (1 - s) else s - 1
  -- geometry of the discs
  have hre : ∀ {s r : ℝ} {z : ℂ}, z ∈ ball (s : ℂ) r → s - r < z.re ∧ z.re < s + r := by
    intro s r z hz
    have h := (Complex.abs_re_le_norm (z - s)).trans_lt (mem_ball_iff_norm.mp hz)
    rw [abs_lt, Complex.sub_re, Complex.ofReal_re] at h
    constructor <;> linarith [h.1, h.2]
  have gneg : ∀ {s : ℝ}, s < 0 → ∀ z ∈ ball (s : ℂ) (rad s), z ∈ cut := by
    intro s hs z hz
    have := (hre hz).2
    simp only [rad, if_pos hs] at this
    exact mem_cut_of_re_neg (by linarith)
  have gmid : ∀ {s : ℝ}, 0 < s → s < 1 → ∀ z ∈ ball (s : ℂ) (rad s), 0 < z.re ∧ ‖z‖ < 1 := by
    intro s hs hs1 z hz
    simp only [rad, if_neg (not_lt.mpr hs.le), if_pos hs1] at hz
    have h2 := (hre hz).1
    have h3 := min_le_left s (1 - s)
    have h4 := min_le_right s (1 - s)
    refine ⟨by linarith, ?_⟩
    have h5 : ‖z‖ ≤ ‖z - s‖ + ‖(s : ℂ)‖ := by simpa using norm_add_le (z - s) (s : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at h5
    have h6 := mem_ball_iff_norm.mp hz
    linarith
  have gpos : ∀ {s : ℝ}, 1 < s → ∀ z ∈ ball (s : ℂ) (rad s), 1 < z.re := by
    intro s hs z hz
    have h2 := (hre hz).1
    simp only [rad, if_neg (not_lt.mpr (zero_lt_one.trans hs).le), if_neg (not_lt.mpr hs.le)] at h2
    linarith
  have tri : ∀ s : ℝ, s ≠ 0 → s ≠ 1 → s < 0 ∨ (0 < s ∧ s < 1) ∨ 1 < s := by
    intro s hs0 hs1
    rcases lt_or_gt_of_ne hs0 with h | h
    · exact Or.inl h
    · rcases lt_or_gt_of_ne hs1 with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr h')
  have Tneg : ∀ {s : ℝ}, s < 0 → Θ s = Φ := fun hs => by
    funext z; simp only [Θ, if_pos hs, Φ]
  have Tmid : ∀ {s : ℝ}, 0 < s → s < 1 → Θ s = fun z => F0 (Complex.log z) * Λ := fun hs hs1 => by
    funext z; simp only [Θ, if_neg (not_lt.mpr hs.le), if_pos hs1]
  have Tpos : ∀ {s : ℝ}, 1 < s → Θ s = fun z => FI (Complex.log z) * T * Λ := fun hs => by
    funext z
    simp only [Θ, if_neg (not_lt.mpr (zero_lt_one.trans hs).le), if_neg (not_lt.mpr hs.le)]
  have slit : ∀ {z : ℂ}, 0 < z.re → z ∈ Complex.slitPlane := fun hz =>
    Complex.mem_slitPlane_iff.mpr (Or.inl hz)
  have lneg : ∀ {z : ℂ}, 0 < z.re → ‖z‖ < 1 → (Complex.log z).re < 0 := fun hz hn => by
    rw [Complex.log_re]; exact log_re_neg (Complex.slitPlane_ne_zero (slit hz)) hn
  have lpos : ∀ {z : ℂ}, 1 < z.re → 0 < (Complex.log z).re := fun {z} hz => by
    rw [Complex.log_re]; exact Real.log_pos (hz.trans_le (Complex.re_le_norm z))
  have unitΦ : ∀ z ∈ cut, IsUnit (Φ z).det := fun z hz => by
    simp only [Φ, det_mul]; exact (hXu _ (bL_mem_strip hz)).mul hΛ
  have holΦ : ∀ i j, DifferentiableOn ℂ (fun z => Φ z i j) cut :=
    hol_mul_const (fun i j => hΦ.differentiableOn_entry i j) Λ
  -- value of the frame at a point, by cases, in the three charts
  have ncut : ∀ {z : ℂ}, z.im = 0 → 0 ≤ z.re → z = (z.re : ℂ) := fun hz _ => by
    apply Complex.ext <;> simp [hz]
  refine ⟨{
    Ψp := Φ, Ψm := Φ
    hol_p := fun i j => (holΦ i j).mono fun z hz => hcim (ne_of_gt hz)
    hol_m := fun i j => (holΦ i j).mono fun z hz => hcim (ne_of_lt hz)
    inv_p := fun z hz => unitΦ z (hcim (ne_of_gt hz))
    inv_m := fun z hz => unitΦ z (hcim (ne_of_lt hz))
    Θ := Θ, rad := rad
    rad_pos := ?_, rad_le := ?_, hol_Θ := ?_, inv_Θ := ?_, above := ?_, below := ?_
    c0 := -1, Fr0 := F0, C0 := 1 * Λ, c0_neg := by norm_num
    hol_Fr0 := fun i j => (h0.differentiableOn_entry i j).mono fun w hw => by
      have : w.re < -1 := hw
      show w.re < 0; linarith
    growth0 := hg0, at0 := ?_
    cI := 1, FrI := FI, CI := T * Λ, cI_pos := one_pos
    hol_FrI := fun i j => (hI.differentiableOn_entry i j).mono fun w hw => by
      have : 1 < w.re := hw
      show 0 < w.re; linarith
    growthI := hgI, atI := ?_
    c1 := -1, W1 := W, C1 := Pmat x y hm * (S * Λ), c1_neg := by norm_num
    hol_W1 := hWh, W1_zero := hW0, W1_lip := hWl, at1 := ?_
    inv_C0 := by rw [Matrix.one_mul]; exact hΛ
    inv_CI := by rw [det_mul]; exact hTu.mul hΛ
    inv_C1 := by rw [det_mul, det_mul]; exact (isUnit_det_Pmat h hm).mul (hSu.mul hΛ)
    below_neg := ?_, below_mid := ?_, below_pos := ?_, at1p := ?_, C1_cov := ?_, C1_line := ?_ }⟩
  · -- rad_pos
    intro s hs0 hs1
    rcases tri s hs0 hs1 with hs | ⟨hs, hs'⟩ | hs
    · simp only [rad, if_pos hs]; linarith
    · simp only [rad, if_neg (not_lt.mpr hs.le), if_pos hs']; exact lt_min hs (by linarith)
    · simp only [rad, if_neg (not_lt.mpr (zero_lt_one.trans hs).le), if_neg (not_lt.mpr hs.le)]
      linarith
  · -- rad_le
    intro s hs0 hs1
    rcases tri s hs0 hs1 with hs | ⟨hs, hs'⟩ | hs
    · simp only [rad, if_pos hs]
      rw [abs_of_neg hs, abs_of_neg (by linarith : s - 1 < 0)]
      constructor <;> linarith
    · simp only [rad, if_neg (not_lt.mpr hs.le), if_pos hs']
      rw [abs_of_pos hs, abs_of_neg (by linarith : s - 1 < 0)]
      exact ⟨min_le_left _ _, (min_le_right _ _).trans (by linarith)⟩
    · simp only [rad, if_neg (not_lt.mpr (zero_lt_one.trans hs).le), if_neg (not_lt.mpr hs.le)]
      rw [abs_of_pos (by linarith : 0 < s), abs_of_pos (by linarith : 0 < s - 1)]
      constructor <;> linarith
  · -- hol_Θ
    intro s hs0 hs1
    rcases tri s hs0 hs1 with hs | ⟨hs, hs'⟩ | hs
    · rw [Tneg hs]; exact fun i j => (holΦ i j).mono (gneg hs)
    · rw [Tmid hs hs']
      exact hol_mul_const (hol_comp_log h0.differentiableOn_entry
        (fun z hz => slit (gmid hs hs' z hz).1)
        fun z hz => lneg (gmid hs hs' z hz).1 (gmid hs hs' z hz).2) Λ
    · rw [Tpos hs]
      exact hol_mul_const (hol_mul_const (hol_comp_log hI.differentiableOn_entry
        (fun z hz => slit (zero_lt_one.trans (gpos hs z hz)))
        fun z hz => lpos (gpos hs z hz)) T) Λ
  · -- inv_Θ
    intro s hs0 hs1 z hz
    rcases tri s hs0 hs1 with hs | ⟨hs, hs'⟩ | hs
    · rw [Tneg hs]; exact unitΦ z (gneg hs z hz)
    · rw [Tmid hs hs']
      simp only [det_mul]
      exact (hu0 _ (lneg (gmid hs hs' z hz).1 (gmid hs hs' z hz).2)).mul hΛ
    · rw [Tpos hs]
      simp only [det_mul]
      exact ((huI _ (lpos (gpos hs z hz))).mul hTu).mul hΛ
  · -- above
    intro s hs0 hs1 z hz hi
    rcases tri s hs0 hs1 with hs | ⟨hs, hs'⟩ | hs
    · rw [Tneg hs]
    · rw [Tmid hs hs']
      simp only [Φ]
      rw [p0 z (hcim (ne_of_gt hi)) (gmid hs hs' z hz).2, bL_of_im_pos hi]
    · rw [Tpos hs]
      simp only [Φ]
      rw [pI z (hcim (ne_of_gt hi)) ((gpos hs z hz).trans_le (Complex.re_le_norm z)),
        bL_of_im_pos hi]
  · -- below
    intro s hs0 hs1
    rcases tri s hs0 hs1 with hs | ⟨hs, hs'⟩ | hs
    · exact ⟨1, one_mem _, fun z hz hi => by rw [Tneg hs, Matrix.mul_one]⟩
    · refine ⟨_, gD.inv hΛ uD, fun z hz hi => ?_⟩
      rw [Tmid hs hs']
      simp only [Φ]
      rw [p0 z (hcim (ne_of_lt hi)) (gmid hs hs' z hz).2, bL_of_im_neg hi, hD]
      simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hΛ,
        mul_nonsing_inv_cancel_left _ _ uD]
    · refine ⟨_, gRD.inv hΛ uRD, fun z hz hi => ?_⟩
      rw [Tpos hs]
      simp only [Φ]
      rw [pI z (hcim (ne_of_lt hi)) ((gpos hs z hz).trans_le (Complex.re_le_norm z)),
        bL_of_im_neg hi, hE, Matrix.mul_assoc _ E T, hrel]
      calc FI (Complex.log z) * T * Λ
          = FI (Complex.log z) * T * ((R * D) * ((R * D)⁻¹ * Λ)) := by
            rw [mul_nonsing_inv_cancel_left _ _ uRD]
        _ = FI (Complex.log z) * (T * (R * D)) * Λ * (Λ⁻¹ * (R * D)⁻¹ * Λ) := by
            simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hΛ]
  · -- at0
    intro w hw
    set z := Complex.exp w
    have hz0 : z ≠ 0 := Complex.exp_ne_zero w
    have hzn : ‖z‖ < 1 := by
      rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr (by linarith)
    have onCut : z ∈ cut → ∃ N ∈ unitaryGroup (Fin m) ℂ, Φ z = F0 w * (1 * Λ) * N := fun hc => by
      obtain ⟨M, hM, he⟩ := s0 (exp_bL hz0 : Complex.exp (bL z) = Complex.exp w)
      exact hM.finish hΛ (by rw [p0 z hc hzn]; exact he)
    split_ifs with hi hi'
    · exact onCut (hcim (ne_of_gt hi))
    · exact onCut (hcim (ne_of_lt hi'))
    · have him : z.im = 0 := le_antisymm (not_lt.mp hi) (not_lt.mp hi')
      have hzr : z.re ≠ 0 := fun h' => hz0 (Complex.ext h' him)
      rcases lt_or_gt_of_ne hzr with hr | hr
      · rw [Tneg hr]; exact onCut (mem_cut_of_re_neg hr)
      · rw [Tmid hr ((Complex.re_le_norm z).trans_lt hzn)]
        obtain ⟨M, hM, he⟩ := s0 (Complex.exp_log hz0 : Complex.exp (Complex.log z) = Complex.exp w)
        exact hM.finish hΛ he
  · -- atI
    intro w hw
    set z := Complex.exp w
    have hz0 : z ≠ 0 := Complex.exp_ne_zero w
    have hzn : 1 < ‖z‖ := by
      rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.mpr (by linarith)
    have onCut : z ∈ cut → ∃ N ∈ unitaryGroup (Fin m) ℂ, Φ z = FI w * (T * Λ) * N := fun hc => by
      obtain ⟨M, hM, he⟩ := sI (exp_bL hz0 : Complex.exp (bL z) = Complex.exp w)
      exact hM.finish hΛ (by rw [pI z hc hzn]; exact he)
    split_ifs with hi hi'
    · exact onCut (hcim (ne_of_gt hi))
    · exact onCut (hcim (ne_of_lt hi'))
    · have him : z.im = 0 := le_antisymm (not_lt.mp hi) (not_lt.mp hi')
      have hzr : z.re ≠ 0 := fun h' => hz0 (Complex.ext h' him)
      rcases lt_or_gt_of_ne hzr with hr | hr
      · rw [Tneg hr]; exact onCut (mem_cut_of_re_neg hr)
      · have h1' : 1 < z.re := by
          have : ‖z‖ = z.re := by
            rw [ncut him hr.le, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
              abs_of_pos hr]
          rwa [this] at hzn
        rw [Tpos h1']
        obtain ⟨M, hM, he⟩ := sI (Complex.exp_log hz0 : Complex.exp (Complex.log z) = Complex.exp w)
        exact hM.finish hΛ he
  · -- at1
    intro w hw
    set z := 1 + Complex.exp w
    have hz1 : z - 1 = Complex.exp w := by simp [z]
    have hzb : z ∈ ball (1 : ℂ) 1 := by
      rw [mem_ball_iff_norm, hz1, Complex.norm_exp]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have hne : z - 1 ≠ 0 := by rw [hz1]; exact Complex.exp_ne_zero w
    have eb : Complex.exp (bL (z - 1)) = Complex.exp w := by rw [exp_bL hne, hz1]
    have el : Complex.exp (Complex.log (z - 1)) = Complex.exp w := by rw [Complex.exp_log hne, hz1]
    have fin : ∀ {V M : Matrix (Fin m) (Fin m) ℂ}, Good Λ M → V = F1 w * S * M →
        ∃ N ∈ unitaryGroup (Fin m) ℂ, V * Λ =
          W (Complex.exp w) * expB x y w * (Pmat x y hm * (S * Λ)) * N := fun hM he => by
      obtain ⟨N, hN, hV⟩ := hM.finish hΛ he
      exact ⟨N, hN, by rw [hV, hW w]; simp only [Matrix.mul_assoc]⟩
    split_ifs with hi hi'
    · obtain ⟨M, hM, he⟩ := s1 eb
      exact fin hM ((n1 z hzb hi).trans he)
    · obtain ⟨M, hM, he⟩ := s1 eb
      exact fin (hM.mul hΛ gD) (by
        rw [n2 z hzb hi', ← Matrix.mul_assoc, he, Matrix.mul_assoc]; rfl)
    · have him : z.im = 0 := le_antisymm (not_lt.mp hi) (not_lt.mp hi')
      have hr0 : 0 < z.re := by simpa using (hre (s := 1) (r := 1) (by simpa using hzb)).1
      have hr1 : z.re ≠ 1 := fun h' => hne (sub_eq_zero.mpr (Complex.ext h' him))
      rcases lt_or_gt_of_ne hr1 with hr | hr
      · rw [Tmid hr0 hr]
        have hzn : ‖z‖ < 1 := by
          rw [ncut him hr0.le, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr
        obtain ⟨M, hM, he⟩ := s1 eb
        exact fin hM ((n3 z ⟨mem_ball_zero_iff.mpr hzn, hzb⟩).trans he)
      · rw [Tpos hr]
        obtain ⟨M, hM, he⟩ := s1 el
        exact fin hM ((n4 z ⟨hzb, hr⟩).trans he)
  · -- below_neg
    intro s hs z hz hi
    rw [Tneg hs]
  · -- below_mid
    intro s hs hs' z hz hi
    rw [Tmid hs hs']
    simp only [Φ]
    rw [p0 z (hcim (ne_of_lt hi)) (gmid hs hs' z hz).2, bL_of_im_neg hi, hD]
    have e : D * Λ = Λ * Dm x := conj_swap hΛ eD
    simp only [Matrix.mul_assoc]
    rw [e]
  · -- below_pos
    intro s hs z hz hi
    rw [Tpos hs]
    simp only [Φ]
    rw [pI z (hcim (ne_of_lt hi)) ((gpos hs z hz).trans_le (Complex.re_le_norm z)),
      bL_of_im_neg hi, hE, Matrix.mul_assoc _ E T, hrel]
    have e : R * D * Λ = Λ * (Rm x y * Dm x) := by
      have e1 : D * Λ = Λ * Dm x := conj_swap hΛ eD
      have e2 : R * Λ = Λ * Rm x y := conj_swap hΛ eR
      rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, e2, Matrix.mul_assoc]
    calc FI (Complex.log z) * (T * (R * D)) * Λ = FI (Complex.log z) * T * (R * D * Λ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e]; simp only [Matrix.mul_assoc]
  · -- at1p
    intro z hi hz
    have hzb : z ∈ ball (1 : ℂ) 1 := by
      rw [mem_ball_iff_norm]
      exact hz.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    have hne : z - 1 ≠ 0 := fun h' => by
      rw [sub_eq_zero.mp h'] at hi; simp at hi
    simp only [Φ]
    rw [n1 z hzb hi, hW, exp_bL hne]
    simp only [Matrix.mul_assoc]
  · -- C1_cov
    exact C1_cov_aux h hm (S * Λ) (by rw [det_mul]; exact hSu.mul hΛ) (by
      rw [← eR, Matrix.mul_inv_rev]; simp only [R, Matrix.mul_assoc]; rfl)
  · -- C1_line
    exact C1_line_aux h hm (S * Λ) (by rw [det_mul]; exact hSu.mul hΛ) (by
      rw [← eR, Matrix.mul_inv_rev]; simp only [R, Matrix.mul_assoc]; rfl)

end Fuchs
