import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Continuous characters of the circle

`circleChar_eq_zsmul`: every continuous additive endomorphism of `ℝ/ℤ` is `x ↦ n • x` for an integer `n`.
Proof (dyadic, no Fourier analysis): near `0` the map lifts to a real map with values in `(-1/4, 1/4)`;
halving is then exact on the dyadic points `1/(N 2^k)`, so `f (t) = λ t` on all dyadic multiples, hence
everywhere by continuity, and `f 1 = 0` forces `λ ∈ ℤ`.
-/

open Filter Topology

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

/-- Two reals with the same image in `ℝ/ℤ` and distance `< 1` are equal. -/
lemma eq_of_coe_eq_of_abs_sub_lt {a b : ℝ} (h : (a : 𝕋) = b) (hab : |a - b| < 1) : a = b := by
  have h0 : ((a - b : ℝ) : 𝕋) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h0
  have hn' : (n : ℝ) = a - b := by simpa using hn
  have : |(n : ℝ)| < 1 := by rwa [hn']
  have hn0 : n = 0 := by
    rw [← Int.cast_abs] at this
    have : |n| < 1 := by exact_mod_cast this
    rw [abs_lt] at this
    omega
  rw [hn0] at hn'
  simp at hn'
  linarith

/-- Every point of the circle has a real representative of absolute value its norm. -/
lemma exists_rep (y : 𝕋) : ∃ r : ℝ, (r : 𝕋) = y ∧ |r| = ‖y‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨x - round x, ?_, ?_⟩
  · have : ((round x : ℝ) : 𝕋) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨round x, by simp⟩
    change ((x - round x : ℝ) : 𝕋) = (x : 𝕋)
    rw [AddCircle.coe_sub, this, sub_zero]
  · change |x - round x| = ‖((x : ℝ) : 𝕋)‖
    rw [UnitAddCircle.norm_eq]

/-- **Characters of the circle.** -/
theorem circleChar_eq_zsmul (f : 𝕋 →+ 𝕋) (hf : Continuous f) : ∃ n : ℤ, ∀ x, f x = n • x := by
  set g : ℝ → 𝕋 := fun t => f (t : 𝕋) with hg_def
  have hg : Continuous g := hf.comp continuous_quotient_mk'
  have gzs : ∀ (m : ℤ) (t : ℝ), g (m * t) = m • g t := by
    intro m t
    simp only [hg_def]
    rw [← map_zsmul]
    congr 1
    rw [← zsmul_eq_mul]
    rfl
  -- a neighbourhood of zero mapped into the ball of radius 1/4
  obtain ⟨δ, hδ, hδg⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → ‖g t‖ < 1 / 4 := by
    have := Metric.continuous_iff.1 hg 0 (1 / 4) (by norm_num)
    obtain ⟨δ, hδ, h⟩ := this
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have := h t (by simpa [Real.dist_eq] using ht)
    simpa [hg_def, dist_zero_right] using this
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  set u : ℕ → ℝ := fun k => 1 / (N * 2 ^ k) with hu
  have upos : ∀ k, 0 < u k := fun k => by simp only [hu]; positivity
  have usmall : ∀ k, |u k| < δ := by
    intro k
    rw [abs_of_pos (upos k)]
    have h1 : 1 / δ < N * 2 ^ k := lt_of_lt_of_le hN (le_mul_of_one_le_right hNpos.le
      (one_le_pow₀ (by norm_num)))
    simp only [hu]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at h1
    linarith
  obtain ⟨c, hc, hcabs⟩ := exists_rep (g (u 0))
  have hc4 : |c| < 1 / 4 := hcabs ▸ hδg _ (usmall 0)
  -- halving is exact
  have hdy : ∀ k, g (u k) = ((c / 2 ^ k : ℝ) : 𝕋) := by
    intro k
    induction k with
    | zero => simpa using hc.symm
    | succ k ih =>
      obtain ⟨d, hd, hdabs⟩ := exists_rep (g (u (k + 1)))
      have hd4 : |d| < 1 / 4 := hdabs ▸ hδg _ (usmall (k + 1))
      have h2 : u k = (2 : ℤ) * u (k + 1) := by
        simp only [hu, pow_succ]; push_cast; field_simp
      have e1 : ((2 * d : ℝ) : 𝕋) = ((c / 2 ^ k : ℝ) : 𝕋) := by
        rw [← ih, h2, gzs, ← hd]
        rw [show (2 * d : ℝ) = ((2 : ℤ) : ℝ) * d by norm_num, ← zsmul_eq_mul]
        rfl
      have hck : |c / 2 ^ k| < 1 / 4 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
        calc |c| / 2 ^ k ≤ |c| := div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
          _ < 1 / 4 := hc4
      have := eq_of_coe_eq_of_abs_sub_lt e1 (by
        calc |2 * d - c / 2 ^ k| ≤ |2 * d| + |c / 2 ^ k| := abs_sub _ _
          _ < 1 := by rw [abs_mul]; norm_num; linarith)
      rw [← hd]
      congr 1
      rw [pow_succ, ← div_div]
      linarith
  set lam : ℝ := N * c with hlam
  have hdy' : ∀ k (m : ℤ), g (m * u k) = ((lam * (m * u k) : ℝ) : 𝕋) := by
    intro k m
    rw [gzs, hdy]
    have : lam * (m * u k) = (m : ℝ) * (c / 2 ^ k) := by
      simp only [hlam, hu]; field_simp
    rw [this, ← zsmul_eq_mul]
    rfl
  -- extend by continuity
  have hall : ∀ t : ℝ, g t = ((lam * t : ℝ) : 𝕋) := by
    intro t
    set s : ℕ → ℝ := fun k => (⌊t / u k⌋ : ℤ) * u k with hs
    have hst : Tendsto s atTop (𝓝 t) := by
      have hu0 : Tendsto u atTop (𝓝 0) := by
        simp only [hu]
        have : Tendsto (fun k : ℕ => (N : ℝ) * 2 ^ k) atTop atTop :=
          Tendsto.const_mul_atTop hNpos (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
        have h := this.inv_tendsto_atTop
        refine h.congr (fun k => ?_)
        simp [one_div]
      have hb : ∀ k, |s k - t| ≤ u k := by
        intro k
        have h1 := Int.floor_le (t / u k)
        have h2 := Int.lt_floor_add_one (t / u k)
        have hk := upos k
        simp only [hs]
        rw [abs_le]
        constructor
        · have : t / u k - 1 < (⌊t / u k⌋ : ℝ) := by linarith
          have := mul_lt_mul_of_pos_right this hk
          rw [sub_mul, div_mul_cancel₀ _ hk.ne'] at this
          linarith
        · have := mul_le_mul_of_nonneg_right h1 hk.le
          rw [div_mul_cancel₀ _ hk.ne'] at this
          linarith
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hu0
      simpa [Real.norm_eq_abs] using hb k
    have h1 : Tendsto (fun k => g (s k)) atTop (𝓝 (g t)) := (hg.tendsto t).comp hst
    have h2 : Tendsto (fun k => ((lam * s k : ℝ) : 𝕋)) atTop (𝓝 ((lam * t : ℝ) : 𝕋)) :=
      ((continuous_quotient_mk'.comp (continuous_const.mul continuous_id)).tendsto t).comp hst
    have h3 : (fun k => g (s k)) = fun k => ((lam * s k : ℝ) : 𝕋) := by
      funext k; exact hdy' k _
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2
  have h1 : ((lam : ℝ) : 𝕋) = 0 := by
    have := hall 1
    rw [mul_one] at this
    rw [← this]
    simp only [hg_def]
    have : ((1 : ℝ) : 𝕋) = 0 := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨1, by simp⟩
    rw [this, map_zero]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h1
  have hn' : (n : ℝ) = lam := by simpa using hn
  refine ⟨n, fun x => ?_⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have := hall t
  simp only [hg_def] at this
  change f (t : 𝕋) = n • (t : 𝕋)
  rw [this, ← hn', ← zsmul_eq_mul]
  rfl

end BridgePlan.Windows
