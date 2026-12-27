import P.QA.MonoFrame

/-!
# QA/AtOne — the covariant at `z = 1` at one quarter (w3-rank.tex `lem:w3-expansion`, `prop:w3-covariant`,
`thm:w3-rank`; quarter/unitary.md l.138–199)

At mass `a = 1/4` (`s = t^{1/4}`, `F_loc = s⁻¹ J + S_D + O(s)`, `Fuchs.expansion_at_one`), with `p = 2k + 4`:

* `logBoundedAtOne_g`: the invariant norm `Gcov p (F(z))` stays bounded at `1` (in the logarithmic sense used by
  `Fuchs.exists_const_of_punctures`);
* `tendsto_minor_zero`: for a fixed vector `x` with `ι_x J = 0` (all list sums zero) every `p × p` minor of a
  compression of `ι_x F_loc` tends to zero.
-/

open Matrix Metric Circle Filter Topology

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- `F` in the local frames at `1`, in the coordinate `t = e^w` -/
def FL (T : Trio m₁ m₂ m₃) (WA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ) (WB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ)
    (WC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ) (w : ℂ) :
    Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
  transform ((Complex.exp w)⁻¹ • T.tauZ (1 + Complex.exp w))
    (blk3 (WA (Complex.exp w) * expB T.A.b T.A.e w) (WB (Complex.exp w) * expB T.B.b T.B.e w)
      (WC (Complex.exp w) * expB T.C.b T.C.e w))

/-- the expansion at the quarter in the frames of the lists: `F_loc = s⁻¹ J + S_D + O(s)` -/
theorem expansion_quarter (hA : T.A.mass = 1 / 4) (hB : T.B.mass = 1 / 4) (hC : T.C.mass = 1 / 4)
    (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e) (FC : UnitaryFrame T.C.b T.C.e) :
    ∃ c K : ℝ, c ≤ FA.c1 ∧ c ≤ FB.c1 ∧ c ≤ FC.c1 ∧ c < 0 ∧ 1 ≤ K ∧ ∀ w : ℂ, w.re < c → ∀ p q r,
      ‖FL T FA.W1 FB.W1 FC.W1 w p q r -
        (Complex.exp (-((1 / 4 : ℝ) : ℂ) * w) * Jform p q r + SD T p q r)‖ ≤
        K * Real.exp (1 / 4 * w.re) := by
  set c₁ := min FA.c1 (min FB.c1 FC.c1)
  obtain ⟨KA, hKA⟩ := FA.W1_lip
  obtain ⟨KB, hKB⟩ := FB.W1_lip
  obtain ⟨KC, hKC⟩ := FC.W1_lip
  set K₁ := max KA (max KB KC)
  have hcA : c₁ ≤ FA.c1 := min_le_left _ _
  have hcB : c₁ ≤ FB.c1 := (min_le_right _ _).trans (min_le_left _ _)
  have hcC : c₁ ≤ FC.c1 := (min_le_right _ _).trans (min_le_right _ _)
  have lipA : ∀ t : ℂ, ‖t‖ < Real.exp c₁ → ∀ i j,
      ‖FA.W1 t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ K₁ * ‖t‖ := fun t ht i j =>
    (hKA t (ht.trans_le (Real.exp_le_exp.mpr hcA)) i j).trans (by gcongr; exact le_max_left _ _)
  have lipB : ∀ t : ℂ, ‖t‖ < Real.exp c₁ → ∀ i j,
      ‖FB.W1 t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ K₁ * ‖t‖ := fun t ht i j =>
    (hKB t (ht.trans_le (Real.exp_le_exp.mpr hcB)) i j).trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  have lipC : ∀ t : ℂ, ‖t‖ < Real.exp c₁ → ∀ i j,
      ‖FC.W1 t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ K₁ * ‖t‖ := fun t ht i j =>
    (hKC t (ht.trans_le (Real.exp_le_exp.mpr hcC)) i j).trans (by
      gcongr; exact (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨c, K, hcc₁, hc0, hexp⟩ := expansion_at_one T hA hB hC (by norm_num) (by norm_num)
    FA.W1 FB.W1 FC.W1 lipA lipB lipC
  refine ⟨c, max K 1, hcc₁.trans hcA, hcc₁.trans hcB, hcc₁.trans hcC, hc0, le_max_right _ _,
    fun w hw p q r => ?_⟩
  have h := hexp w hw p q r
  rw [show ((1 - 3 * (1 / 4) : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- a fixed vector: the contraction `ι_x τ` as a form that is linear in the first slot -/
def freeze {ι : Type*} [Fintype ι] (x : ι → ℂ) (τ : ι → ι → ι → ℂ) : ι → ι → ι → ℂ :=
  fun u v w => star (x u) * ctr τ x v w

theorem ctr_freeze {ι : Type*} [Fintype ι] (x y : ι → ℂ) (τ : ι → ι → ι → ℂ) :
    ctr (freeze x τ) y = (y ⬝ᵥ star x) • ctr τ x := by
  ext v w
  simp only [ctr, freeze, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exists_mu (T : Trio m₁ m₂ m₃) : ∃ μ : ℝ, 0 ≤ μ ∧ ∀ p q r, ‖SD T p q r‖ ≤ μ := by
  refine ⟨∑ p, ∑ q, ∑ r, ‖SD T p q r‖, by positivity, fun p q r => ?_⟩
  exact (Finset.single_le_sum (f := fun r => ‖SD T p q r‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ r)).trans ((Finset.single_le_sum (f := fun q => ∑ r, ‖SD T p q r‖)
        (fun _ _ => by positivity) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun p => ∑ q, ∑ r, ‖SD T p q r‖)
        (fun _ _ => by positivity) (Finset.mem_univ p)))

theorem norm_ctr_le {ι : Type*} [Fintype ι] (τ : ι → ι → ι → ℂ) {β : ℝ} (hτ : ∀ a b d, ‖τ a b d‖ ≤ β)
    {x : ι → ℂ} (hx : ∀ u, ‖x u‖ ≤ 1) (v w : ι) : ‖ctr τ x v w‖ ≤ Fintype.card ι * β := by
  calc ‖ctr τ x v w‖ ≤ ∑ u, ‖x u * τ u v w‖ := norm_sum_le _ _
    _ ≤ ∑ _u : ι, β := Finset.sum_le_sum fun u _ => by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hx u)).trans (hτ u v w)
    _ = _ := by simp

theorem rank_smul_le' {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (M : Matrix ι ι ℂ) :
    (c • M).rank ≤ M.rank := by
  have h : c • M = (c • (1 : Matrix ι ι ℂ)) * M := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [h]; exact rank_mul_le_right _ _

theorem compress_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {τ τ' : ι → ι → ι → ℂ} {x : ι → ℂ}
    (h : ctr τ x = ctr τ' x) (a b : Fin p → ι → ℂ) : compress τ x a b = compress τ' x a b := by
  funext i j; show a i ⬝ᵥ (ctr τ x *ᵥ b j) = a i ⬝ᵥ (ctr τ' x *ᵥ b j); rw [h]

/-- a minor of a compression is bounded by the covariant -/
theorem norm_minor_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (τ : ι → ι → ι → ℂ) {x : ι → ℂ}
    (hx0 : x ≠ 0) (a b : Fin p → ι → ℂ) :
    ‖(compress τ x a b).det‖ ≤ ‖(enorm x : ℂ) ^ p * (∏ i, (enorm (a i) : ℂ)) *
      (∏ j, (enorm (b j) : ℂ))‖ * Gcov p τ := by
  rw [det_compress_eq_nrm, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases h0 : (∀ i, a i ≠ 0) ∧ ∀ j, b j ≠ 0
  · exact (hmap p τ).norm_coe_le_norm ⟨(nrm x, fun i => nrm (a i), fun j => nrm (b j)),
      nrm_mem_usph hx0, fun i => nrm_mem_usph (h0.1 i), fun j => nrm_mem_usph (h0.2 j)⟩
  · have : (compress τ (nrm x) (fun i => nrm (a i)) fun j => nrm (b j)).det = 0 := by
      rw [not_and_or] at h0
      push Not at h0
      rcases h0 with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact det_eq_zero_of_row_eq_zero i fun j => by simp [compress, hi, nrm]
      · exact det_eq_zero_of_column_eq_zero j fun i => by simp [compress, hj, nrm]
    rw [this, norm_zero]; exact norm_nonneg _

/-- **the constant term vanishes when `ι_x J = 0`** -/
theorem tendsto_minor_zero (hA : T.A.mass = 1 / 4) (hB : T.B.mass = 1 / 4) (hC : T.C.mass = 1 / 4)
    (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e) (FC : UnitaryFrame T.C.b T.C.e)
    (k₂ : ℕ) (hk : ∀ x, (ctr (SD T) x).rank ≤ k₂) {x : Idx m₁ m₂ m₃ → ℂ} (hx : x ∈ usph _)
    (hJ : ctr (Jform (F := ℂ)) x = 0) (a b : Fin (k₂ + 4) → Idx m₁ m₂ m₃ → ℂ) :
    Tendsto (fun w => (compress (FL T FA.W1 FB.W1 FC.W1 w) x a b).det)
      (comap Complex.re atBot) (𝓝 0) := by
  obtain ⟨c, K, -, -, -, hc0, hK1, hexp⟩ := expansion_quarter hA hB hC FA FB FC
  obtain ⟨μ, hμ0, hμ⟩ := exists_mu T
  set n : ℝ := (Fintype.card (Idx m₁ m₂ m₃) : ℝ)
  have hn : 0 ≤ n := by positivity
  have hx1 := norm_le_one_of_mem_usph hx
  have hxx : x ⬝ᵥ star x = 1 := by
    rw [dotProduct_comm, ← sum_norm_sq_eq, show ∑ i, ‖x i‖ ^ 2 = 1 from hx]; simp
  obtain ⟨Cs, ρ₀, hCs, hρ₀, hsplit⟩ := exists_Gcov_le_split (ι := Idx m₁ m₂ m₃) (k₂ + 4) (n * μ)
  -- the frozen forms
  set R : ℂ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun w p q r =>
    FL T FA.W1 FB.W1 FC.W1 w p q r - (Complex.exp (-((1 / 4 : ℝ) : ℂ) * w) * Jform p q r + SD T p q r)
  have hctr : ∀ w, ctr (FL T FA.W1 FB.W1 FC.W1 w) x = ctr (SD T) x + ctr (R w) x := by
    intro w
    have h1 : FL T FA.W1 FB.W1 FC.W1 w = fun p q r => (SD T p q r + R w p q r) +
        Complex.exp (-((1 / 4 : ℝ) : ℂ) * w) * Jform p q r := by
      funext p q r; simp only [R]; ring
    rw [h1, ctr_add, ctr_add]
    have h2 : ctr (fun p q r => Complex.exp (-((1 / 4 : ℝ) : ℂ) * w) * Jform p q r) x =
        Complex.exp (-((1 / 4 : ℝ) : ℂ) * w) • ctr (Jform (F := ℂ)) x := by
      ext v u
      simp only [ctr, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, hJ, smul_zero, add_zero]
  have hfr : ∀ τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ, ∀ β : ℝ,
      (∀ p q r, ‖τ p q r‖ ≤ β) → ∀ p q r, ‖freeze x τ p q r‖ ≤ n * β := by
    intro τ β hβ p q r
    simp only [freeze, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hx1 p)).trans (norm_ctr_le τ hβ hx1 q r)
  -- the constant depending on `a`, `b`
  set Cab : ℝ := ‖(enorm x : ℂ) ^ (k₂ + 4) * (∏ i, (enorm (a i) : ℂ)) * (∏ j, (enorm (b j) : ℂ))‖
  have hbd : ∀ w : ℂ, w.re < c → n * (K * Real.exp (1 / 4 * w.re)) ≤ ρ₀ →
      ‖(compress (FL T FA.W1 FB.W1 FC.W1 w) x a b).det‖ ≤
        Cab * (Cs * (n * (K * Real.exp (1 / 4 * w.re))) ^ 2 * (1 + 0) ^ 2) := by
    intro w hw hρ
    set τ' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun p q r =>
      freeze x (SD T) p q r + freeze x (R w) p q r + 0
    have hR : ∀ p q r, ‖R w p q r‖ ≤ K * Real.exp (1 / 4 * w.re) := hexp w hw
    have h1 := hsplit (freeze x (SD T)) (freeze x (R w)) (fun _ _ _ => 0)
      (n * (K * Real.exp (1 / 4 * w.re))) 0
      (fun y => by
        rw [ctr_freeze]
        have := hk x
        have h2 := rank_smul_le' (y ⬝ᵥ star x) (ctr (SD T) x)
        omega)
      (fun y => by
        have : ctr (fun _ _ _ : Idx m₁ m₂ m₃ => (0 : ℂ)) y = 0 := by ext; simp [ctr]
        rw [this, rank_zero]; omega)
      (hfr _ _ hμ) (by positivity) hρ (hfr _ _ hR) le_rfl (fun _ _ _ => by simp)
    have h3 : ctr τ' x = ctr (FL T FA.W1 FB.W1 FC.W1 w) x := by
      have : τ' = fun p q r => freeze x (SD T) p q r + freeze x (R w) p q r := by
        funext p q r; simp [τ']
      rw [this, ctr_add, ctr_freeze, ctr_freeze, hxx, one_smul, one_smul, hctr]
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxx
    rw [compress_congr h3.symm]
    exact (norm_minor_le τ' hx0 a b).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have hlim : Tendsto (fun w : ℂ => Real.exp (1 / 4 * w.re)) (comap Complex.re atBot) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_comap)
  have hlim1 : Tendsto (fun w : ℂ => n * (K * Real.exp (1 / 4 * w.re))) (comap Complex.re atBot) (𝓝 0) := by
    simpa using (hlim.const_mul K).const_mul n
  have hlim2 : Tendsto (fun w : ℂ => Cab * (Cs * (n * (K * Real.exp (1 / 4 * w.re))) ^ 2 * (1 + 0) ^ 2))
      (comap Complex.re atBot) (𝓝 0) := by
    have h := (((hlim1.pow 2).const_mul Cs).mul_const ((1 + 0 : ℝ) ^ 2)).const_mul Cab
    convert h using 2
    simp
  refine squeeze_zero_norm' ?_ hlim2
  filter_upwards [tendsto_comap.eventually (eventually_lt_atBot c), hlim1.eventually (ge_mem_nhds hρ₀)]
    with w h1 h2 using hbd w h1 h2

/-- the same for every nonzero vector -/
theorem tendsto_minor_zero' (hA : T.A.mass = 1 / 4) (hB : T.B.mass = 1 / 4) (hC : T.C.mass = 1 / 4)
    (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e) (FC : UnitaryFrame T.C.b T.C.e)
    (k₂ : ℕ) (hk : ∀ x, (ctr (SD T) x).rank ≤ k₂) {x : Idx m₁ m₂ m₃ → ℂ} (hx : x ≠ 0)
    (hJ : ctr (Jform (F := ℂ)) x = 0) (a b : Fin (k₂ + 4) → Idx m₁ m₂ m₃ → ℂ) :
    Tendsto (fun w => (compress (FL T FA.W1 FB.W1 FC.W1 w) x a b).det)
      (comap Complex.re atBot) (𝓝 0) := by
  have hJ' : ctr (Jform (F := ℂ)) (nrm x) = 0 := by
    have h : ∀ c : ℂ, ctr (Jform (F := ℂ)) (c • x) = c • ctr (Jform (F := ℂ)) x := fun c => by
      ext v w
      simp only [ctr, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [nrm, h, hJ, smul_zero]
  have h := (tendsto_minor_zero hA hB hC FA FB FC k₂ hk (nrm_mem_usph hx) hJ'
    (fun i => nrm (a i)) (fun j => nrm (b j))).const_mul ((enorm x : ℂ) ^ (k₂ + 4) *
      (∏ i, (enorm (a i) : ℂ)) * (∏ j, (enorm (b j) : ℂ)))
  rw [mul_zero] at h
  exact h.congr fun w => (det_compress_eq_nrm _ x a b).symm

/-- **the covariant stays bounded at `1`** -/
theorem logBoundedAtOne_g (hA : T.A.mass = 1 / 4) (hB : T.B.mass = 1 / 4) (hC : T.C.mass = 1 / 4)
    (FA : UnitaryFrame T.A.b T.A.e) (FB : UnitaryFrame T.B.b T.B.e) (FC : UnitaryFrame T.C.b T.C.e)
    (k₂ : ℕ) (hk : ∀ x, (ctr (SD T) x).rank ≤ k₂) :
    LogBoundedAtOne C(Kset (Idx m₁ m₂ m₃) (k₂ + 4), ℂ) (fun z => Gcov (k₂ + 4) (Fz T FA FB FC z)) := by
  obtain ⟨c, K, hcA, hcB, hcC, hc0, hK1, hexp⟩ := expansion_quarter hA hB hC FA FB FC
  obtain ⟨μ, hμ0, hμ⟩ := exists_mu T
  obtain ⟨Cs, ρ₀, hCs, hρ₀, hsplit⟩ := exists_Gcov_le_split (ι := Idx m₁ m₂ m₃) (k₂ + 4) μ
  obtain ⟨cT, hcT, htr⟩ := exists_Gcov_transform_le (k₂ + 4) (blk3 FA.C1 FB.C1 FC.C1)
  have hK0 : 0 < K := one_pos.trans_le hK1
  set c₂ := min c (Real.log (ρ₀ / K) * 4)
  have hc₂ : c₂ ≤ c := min_le_left _ _
  have hbound : ∀ w : ℂ, w.re < c₂ → Gcov (k₂ + 4) (Fz T FA FB FC (1 + Complex.exp w)) ≤
      cT * (Cs * K ^ 2 * 4) := by
    intro w hw
    have hwc : w.re < c := hw.trans_le hc₂
    rw [Gcov_Fz_at_one (k₂ + 4) FA FB FC (hwc.trans_le hcA) (hwc.trans_le hcB) (hwc.trans_le hcC)]
    refine (htr _).trans (mul_le_mul_of_nonneg_left ?_ hcT)
    set N : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
      fun p q r => Complex.exp (-((1 / 4 : ℝ) : ℂ) * w) * Jform p q r
    set R : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
      fun p q r => FL T FA.W1 FB.W1 FC.W1 w p q r - (N p q r + SD T p q r)
    have hFL : FL T FA.W1 FB.W1 FC.W1 w = fun p q r => SD T p q r + R p q r + N p q r := by
      funext p q r; simp only [R]; ring
    change Gcov (k₂ + 4) (FL T FA.W1 FB.W1 FC.W1 w) ≤ _
    set E := Real.exp (1 / 4 * w.re)
    have hE : 0 < E := Real.exp_pos _
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hN : ∀ p q r, ‖N p q r‖ ≤ E⁻¹ := by
      intro p q r
      simp only [N, norm_mul, Complex.norm_exp]
      have : (-((1 / 4 : ℝ) : ℂ) * w).re = -(1 / 4 * w.re) := by simp
      rw [this, Real.exp_neg]
      exact mul_le_of_le_one_right (inv_pos.mpr hE).le (norm_Jform_le p q r)
    have hρ : K * E ≤ ρ₀ := by
      have h1 : 1 / 4 * w.re ≤ Real.log (ρ₀ / K) := by
        have := hw.le.trans (min_le_right _ _); linarith
      calc K * E ≤ K * (ρ₀ / K) := by
            gcongr; exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (by positivity))
        _ = ρ₀ := by field_simp
    have hrN : ∀ x, (ctr N x).rank ≤ 2 := by
      intro x
      have : N = Complex.exp (-((1 / 4 : ℝ) : ℂ) * w) • Jform := by funext p q r; simp [N]
      rw [this, rank_ctr_smul _ (Complex.exp_ne_zero _)]
      exact rank_ctr_Jform_le_two x
    have hsp := hsplit (SD T) R N (K * E) E⁻¹ (fun x => by have := hk x; omega) hrN hμ
      (by positivity) hρ (hexp w hwc) (inv_pos.mpr hE).le hN
    rw [← hFL] at hsp
    refine hsp.trans ?_
    have h5 : E * (1 + E⁻¹) ≤ 2 := by
      rw [mul_add, mul_one, mul_inv_cancel₀ hE.ne']; linarith
    calc Cs * (K * E) ^ 2 * (1 + E⁻¹) ^ 2 = Cs * K ^ 2 * (E * (1 + E⁻¹)) ^ 2 := by ring
      _ ≤ Cs * K ^ 2 * 2 ^ 2 := by gcongr
      _ = Cs * K ^ 2 * 4 := by norm_num
  have hexp1 : ∀ w : ℂ, w.re < c₂ → ‖Complex.exp w‖ < 1 := fun w hw => by
    rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr (by linarith [hw.trans_le hc₂])
  refine ⟨c₂, fun w => hmap (k₂ + 4) (transform ((1 + Complex.exp w - 1)⁻¹ • T.tauZ (1 + Complex.exp w))
      (blk3 (FA.W1 (Complex.exp w) * expB T.A.b T.A.e w * FA.C1)
        (FB.W1 (Complex.exp w) * expB T.B.b T.B.e w * FB.C1)
        (FC.W1 (Complex.exp w) * expB T.C.b T.C.e w * FC.C1))), ?_, ?_, ?_⟩
  · intro w hw
    have hw' : w.re < c₂ := hw
    have hz0 : 1 + Complex.exp w ≠ 0 := fun h => by
      have h1 := hexp1 w hw'
      rw [show Complex.exp w = -1 by linear_combination h] at h1
      simp at h1
    have hz1 : 1 + Complex.exp w ≠ 1 := fun h => Complex.exp_ne_zero w (by linear_combination h)
    have hfr : ∀ {m : ℕ} {xs ys : Fin m → ℝ} (F : UnitaryFrame xs ys), c ≤ F.c1 → ∀ i j,
        DifferentiableAt ℂ (fun w => (F.W1 (Complex.exp w) * expB xs ys w * F.C1) i j) w := by
      intro m xs ys F hF
      refine differentiableAt_mul_const F.C1 fun i j => ?_
      simp only [Matrix.mul_apply]
      refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.mul ?_ ?_
      · have h1 : Complex.exp w ∈ ball (0 : ℂ) (Real.exp F.c1) := by
          rw [mem_ball_zero_iff, Complex.norm_exp]
          exact Real.exp_lt_exp.mpr ((hw'.trans_le hc₂).trans_le hF)
        exact ((F.hol_W1 i k).differentiableAt (isOpen_ball.mem_nhds h1)).comp w
          Complex.differentiableAt_exp
      · simp only [expB_apply]
        fun_prop
    refine (differentiableAt_hmap (k₂ + 4) fun a b d => differentiableAt_transform (fun a b d => ?_)
      (differentiableAt_blk3 (hfr FA hcA) (hfr FB hcB) (hfr FC hcC)) a b d).differentiableWithinAt
    simp only [Pi.smul_apply, smul_eq_mul]
    have he : DifferentiableAt ℂ (fun v : ℂ => 1 + Complex.exp v) w := by fun_prop
    exact ((he.sub_const 1).inv (sub_ne_zero.mpr hz1)).mul
      (DifferentiableAt.comp (g := fun v => T.tauZ v a b d) (f := fun v : ℂ => 1 + Complex.exp v) w
        (differentiableAt_tauZ_entry T hz0 a b d) he)
  · intro w hw
    have hwc : w.re < c := lt_of_lt_of_le hw hc₂
    beta_reduce
    rw [Gcov_Fz_at_one (k₂ + 4) FA FB FC (hwc.trans_le hcA) (hwc.trans_le hcB) (hwc.trans_le hcC),
      transform_transform, blk3_mul, show (1 + Complex.exp w - 1) = Complex.exp w by ring]
    rfl
  · refine ⟨cT * (Cs * K ^ 2 * 4), ?_⟩
    rintro _ ⟨z, ⟨hz1, hz⟩, rfl⟩
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have h := hbound (Complex.log (z - 1)) (by
      rw [Complex.log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz1')]; exact hz)
    rwa [Complex.exp_log hz1', add_sub_cancel] at h

end Fuchs
