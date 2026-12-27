import P.Bridge.Reduce.L10Window

/-!
# Block `Reduce`, layer `L11Phase`: 5.7–5.8, functions on the circle with integer differences

The one-dimensional part of the spectral-lines lemma (paper w5, Lemma `lem:lines`, the Claim):

* `circle_ae_eq_zero`: Fourier uniqueness on `𝕋`;
* `eigen_phase`: a measurable `f : 𝕋 → 𝕋` with `f(t + s) − f(t)` a.e. constant for every `s` is
  `k t + c` a.e. (an eigenfunction of all translations is a character);
* `phase_of_intDiff`: if all `q`-th differences of a measurable real `f` are integers a.e., then
  `f ≡ k t + c (mod 1)` a.e. (induction; the slopes of the first differences form an additive map
  `𝕋 → ℤ`, hence vanish; no continuity argument is needed);
* `mean_of_phase`: a `[0, 1]`-valued function `≡ k t + c` with `k ≠ 0` has mean `1/2`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BridgePlan.Circ

local notation "𝕋" => UnitAddCircle

open BridgePlan.Torus.G10 (ex ex_add ex_zero norm_ex ex_injective continuous_ex ex_neg)

/-! ### Fourier uniqueness on the circle -/

lemma fourier_eq_ex (n : ℤ) (t : 𝕋) : (AddCircle.fourier n t : ℂ) = ex (n • t) := by
  rw [AddCircle.fourier_apply]; rfl

theorem circle_ae_eq_zero {φ : 𝕋 → ℂ} (hφ : Integrable φ)
    (h : ∀ n : ℤ, ∫ t, φ t * ex (n • t) = 0) : φ =ᵐ[volume] 0 :=
  ae_eq_zero_of_forall_integral_mul (B := range (AddCircle.fourier (T := 1)))
    AddCircle.span_fourier_closure_eq_top hφ (by
      rintro _ ⟨n, rfl⟩
      simpa only [fourier_eq_ex] using h n)

lemma integrable_of_norm_le_one {φ : 𝕋 → ℂ} (hφ : Measurable φ) (h : ∀ t, ‖φ t‖ ≤ 1) :
    Integrable φ :=
  Integrable.mono' (integrable_const (1 : ℝ)) hφ.aestronglyMeasurable (Eventually.of_forall h)

lemma ex_ne_one {s : 𝕋} (hs : s ≠ 0) : ex s ≠ 1 := fun h => hs (ex_injective (by rw [h, ex_zero]))

lemma exists_zsmul_eq_half {m : ℤ} (hm : m ≠ 0) : ∃ s : 𝕋, m • s = ((1 / 2 : ℝ) : 𝕋) := by
  refine ⟨((1 / (2 * m) : ℝ) : 𝕋), ?_⟩
  rw [coe_zsmul]
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  field_simp

/-! ### Eigenfunctions of translations -/

/-- **An eigenfunction of all translations is a character.** -/
theorem eigen_phase {f : 𝕋 → 𝕋} (hf : Measurable f)
    (h : ∀ s, ∃ c : 𝕋, ∀ᵐ t, f (t + s) - f t = c) : ∃ (k : ℤ) (c : 𝕋), ∀ᵐ t, f t = k • t + c := by
  set u : 𝕋 → ℂ := fun t => ex (f t)
  have hu : Measurable u := continuous_ex.measurable.comp hf
  have hun : ∀ t, ‖u t‖ = 1 := fun t => norm_ex _
  have hmeas : ∀ k : ℤ, Measurable fun t => u t * ex (k • t) := fun k =>
    hu.mul (continuous_ex.comp (continuous_zsmul k)).measurable
  have hint : ∀ k : ℤ, Integrable fun t => u t * ex (k • t) := fun k =>
    integrable_of_norm_le_one (hmeas k) fun t => by rw [norm_mul, hun, norm_ex, one_mul]
  -- a nonzero coefficient
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, ∫ t, u t * ex (k₀ • t) ≠ 0 := by
    by_contra hno
    push Not at hno
    have h0 := circle_ae_eq_zero (integrable_of_norm_le_one hu fun t => (hun t).le) hno
    obtain ⟨t, ht⟩ := h0.exists
    have := hun t; rw [ht] at this; simp at this
  set I := ∫ t, u t * ex (k₀ • t)
  -- the eigenvalues
  have hc : ∀ s, ∀ᵐ t, f (t + s) - f t = (-k₀) • s := by
    intro s
    obtain ⟨c, hcs⟩ := h s
    have h1 : ∫ t, u (t + s) * ex (k₀ • (t + s)) = I :=
      integral_add_right_eq_self (fun t => u t * ex (k₀ • t)) s
    have h2 : ∫ t, u (t + s) * ex (k₀ • (t + s)) = ex c * ex (k₀ • s) * I := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hcs.mono fun t ht => ?_)
      have : f (t + s) = f t + c := by rw [← ht]; abel
      simp only [u, this, smul_add, ex_add]; ring
    have h3 : ex (c + k₀ • s) = 1 := by
      have : (ex c * ex (k₀ • s) - 1) * I = 0 := by rw [sub_mul, one_mul, ← h2, h1, sub_self]
      rw [ex_add]; exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hk₀)
    have h4 : c = (-k₀) • s := by
      have := ex_injective (h3.trans ex_zero.symm)
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
    exact hcs.mono fun t ht => ht.trans h4
  -- the normalized function is invariant
  set w : 𝕋 → ℂ := fun t => ex (f t + k₀ • t)
  have hw : Measurable w := continuous_ex.measurable.comp (hf.add (continuous_zsmul k₀).measurable)
  have hwn : ∀ t, ‖w t‖ = 1 := fun t => norm_ex _
  have hwinv : ∀ s, ∀ᵐ t, w (t + s) = w t := fun s => (hc s).mono fun t ht => by
    simp only [w]; congr 1
    have : f (t + s) = f t + (-k₀) • s := by rw [← ht]; abel
    rw [this, smul_add, neg_smul]; abel
  have hwmeas : ∀ m : ℤ, Measurable fun t => w t * ex (m • t) := fun m =>
    hw.mul (continuous_ex.comp (continuous_zsmul m)).measurable
  have hcoef : ∀ m : ℤ, m ≠ 0 → ∫ t, w t * ex (m • t) = 0 := by
    intro m hm
    obtain ⟨s, hs⟩ := exists_zsmul_eq_half hm
    have h1 : ∫ t, w (t + s) * ex (m • (t + s)) = ∫ t, w t * ex (m • t) :=
      integral_add_right_eq_self (fun t => w t * ex (m • t)) s
    have h2 : ∫ t, w (t + s) * ex (m • (t + s)) = ex (m • s) * ∫ t, w t * ex (m • t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((hwinv s).mono fun t ht => ?_)
      simp only [ht, smul_add, ex_add]; ring
    have hne : ex (m • s) ≠ 1 := by rw [hs]; exact ex_ne_one half_ne_zero
    have : (ex (m • s) - 1) * ∫ t, w t * ex (m • t) = 0 := by rw [sub_mul, one_mul, ← h2, h1, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  set W₀ := ∫ t, w t
  have hconst : (fun t => w t - W₀) =ᵐ[volume] 0 := by
    apply circle_ae_eq_zero (integrable_of_norm_le_one hw (fun t => (hwn t).le) |>.sub
      (integrable_const _))
    intro n
    have hi : Integrable fun t => w t * ex (n • t) :=
      integrable_of_norm_le_one (hwmeas n) fun t => by rw [norm_mul, hwn, norm_ex, one_mul]
    show ∫ t, (w t - W₀) * ex (n • t) = 0
    simp only [sub_mul]
    have hi2 : Integrable fun t => W₀ * ex (n • t) :=
      (integrable_of_norm_le_one (continuous_ex.comp (continuous_zsmul n)).measurable
        fun t => (norm_ex _).le).const_mul W₀
    rw [integral_sub hi hi2, integral_const_mul]
    by_cases hn : n = 0
    · subst hn; simp [W₀, ex_zero]
    · rw [hcoef n hn, integral_ex_zsmul hn, mul_zero, sub_zero]
  obtain ⟨t₀, ht₀⟩ := hconst.exists
  have hW : W₀ = w t₀ := (sub_eq_zero.1 ht₀).symm
  refine ⟨-k₀, f t₀ + k₀ • t₀, hconst.mono fun t ht => ?_⟩
  have h1 : w t = w t₀ := by rw [← hW]; exact sub_eq_zero.1 ht
  have h2 := ex_injective h1
  rw [neg_smul]
  calc f t = f t + k₀ • t - k₀ • t := by abel
    _ = f t₀ + k₀ • t₀ - k₀ • t := by rw [h2]
    _ = -(k₀ • t) + (f t₀ + k₀ • t₀) := by abel

/-! ### Uniqueness of the slope and additive maps to `ℤ` -/

lemma slope_eq_zero {k : ℤ} {c : 𝕋} (h : ∀ᵐ t : 𝕋, k • t = c) : k = 0 := by
  by_contra hk
  have h1 : ∫ t : 𝕋, ex (k • t) = ex c := by
    rw [integral_congr_ae (h.mono fun t ht => by rw [ht])]; simp
  rw [integral_ex_zsmul hk] at h1
  have := norm_ex c; rw [← h1] at this; simp at this

lemma slope_unique {k k' : ℤ} {c c' : 𝕋} (h : ∀ᵐ t : 𝕋, k • t + c = k' • t + c') : k = k' := by
  have := slope_eq_zero (k := k - k') (c := c' - c) (h.mono fun t ht => by
    rw [sub_smul, sub_eq_sub_iff_add_eq_add, ht]; abel)
  omega

lemma addMap_eq_zero (n : 𝕋 → ℤ) (h : ∀ s s', n (s + s') = n s + n s') (s : 𝕋) : n s = 0 := by
  have hn : ∀ (N : ℕ) (s' : 𝕋), n (N • s') = N * n s' := by
    intro N s'
    induction N with
    | zero =>
      have := h 0 0; simp only [add_zero] at this; simp; omega
    | succ N ih => rw [succ_nsmul, h, ih]; push_cast; ring
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective s
  set N := (n x).natAbs + 1
  have hN : (N : ℝ) ≠ 0 := by positivity
  have hx : (x : 𝕋) = N • (((x / N : ℝ)) : 𝕋) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; congr 1; field_simp
  have hdvd : (N : ℤ) ∣ n x := ⟨n ((x / N : ℝ) : 𝕋), by rw [hx, hn]⟩
  have hlt : (n x).natAbs < N := Nat.lt_succ_self _
  have := Int.natAbs_dvd_natAbs.2 hdvd
  simp only [Int.natAbs_natCast] at this
  have h0 := Nat.eq_zero_of_dvd_of_lt this hlt
  omega

/-! ### Integer differences -/

/-- All `q`-th differences of `f` are integers almost everywhere. -/
def IntDiff : ℕ → (𝕋 → ℝ) → Prop
  | 0, f => ∀ᵐ t, ∃ m : ℤ, f t = m
  | q + 1, f => ∀ s, IntDiff q (fun t => f (t + s) - f t)

lemma ae_comp_add {p : 𝕋 → Prop} (h : ∀ᵐ t, p t) (s : 𝕋) : ∀ᵐ t, p (t + s) :=
  (measurePreserving_add_right (volume : Measure 𝕋) s).quasiMeasurePreserving.ae (p := p) h

/-- **The Claim of Lemma `lem:lines`.** -/
theorem phase_of_intDiff : ∀ (q : ℕ) (f : 𝕋 → ℝ), Measurable f → IntDiff q f →
    ∃ (k : ℤ) (c : 𝕋), ∀ᵐ t, (f t : 𝕋) = k • t + c
  | 0, f, _, h => ⟨0, 0, h.mono fun t ⟨m, hm⟩ => by
      rw [hm, zero_smul, add_zero]; exact (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by simp⟩⟩
  | q + 1, f, hf, h => by
    have hk := fun s => phase_of_intDiff q (fun t => f (t + s) - f t)
      ((hf.comp (measurable_add_const s)).sub hf) (h s)
    choose k c hkc using hk
    have hadd : ∀ s s', k (s + s') = k s + k s' := by
      intro s s'
      apply slope_unique (c := c (s + s')) (c' := k s • s' + c s + c s')
      filter_upwards [hkc (s + s'), ae_comp_add (hkc s) s', hkc s'] with t h1 h2 h3
      rw [← h1]
      have : f (t + (s + s')) - f t = (f (t + s' + s) - f (t + s')) + (f (t + s') - f t) := by
        rw [add_comm s s', ← add_assoc]; ring
      rw [this, AddCircle.coe_add, h2, h3, add_smul, smul_add]; abel
    have hk0 : ∀ s, k s = 0 := addMap_eq_zero k hadd
    apply eigen_phase ((AddCircle.continuous_mk' (1 : ℝ)).measurable.comp hf)
    intro s
    refine ⟨c s, (hkc s).mono fun t ht => ?_⟩
    simp only [Function.comp_apply, hk0, zero_smul, zero_add] at ht ⊢
    rw [← ht, AddCircle.coe_sub]; rfl

/-! ### The mean of a phase -/

/-- **A `[0, 1]`-valued function `≡ k t + c` with `k ≠ 0` has mean `1/2`.** -/
theorem mean_of_phase {G : 𝕋 → ℝ} (hG : Measurable G) (h01 : ∀ t, G t ∈ Icc (0 : ℝ) 1) {k : ℤ}
    (hk : k ≠ 0) {c : 𝕋} (h : ∀ᵐ t, (G t : 𝕋) = k • t + c) : ∫ t, G t = 1 / 2 := by
  -- a reflection `τ` with `k τ(t) + c = −(k t + c)`
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : 𝕋, k • s₀ = -(c + c) := by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (-(c + c))
    refine ⟨((x / k : ℝ) : 𝕋), ?_⟩
    rw [coe_zsmul, ← hx]; congr 1
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    field_simp
  set τ : 𝕋 → 𝕋 := fun t => -t + s₀
  have hτ : ∀ t, k • τ t + c = -(k • t + c) := fun t => by
    simp only [τ, smul_add, smul_neg, hs₀]; abel
  -- the zero set of the phase is null
  have hnull : ∀ᵐ t : 𝕋, k • t + c ≠ 0 := by
    have hmp := Measure.measurePreserving_zsmul (volume : Measure 𝕋) hk
    have h0 : volume ((fun t : 𝕋 => k • t) ⁻¹' {-c}) = 0 := by
      rw [hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
      exact measure_singleton _
    rw [ae_iff]
    refine measure_mono_null (fun t ht => ?_) h0
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at ht
    simp only [mem_preimage, mem_singleton_iff]
    exact eq_neg_of_add_eq_zero_left ht
  have hτmp : MeasurePreserving τ (volume : Measure 𝕋) volume :=
    (measurePreserving_add_right volume s₀).comp (Measure.measurePreserving_neg volume)
  have hhτ : ∀ᵐ t, (G (τ t) : 𝕋) = k • τ t + c := hτmp.quasiMeasurePreserving.ae (p := fun u =>
    (G u : 𝕋) = k • u + c) h
  have hsum : ∀ᵐ t, G t + G (τ t) = 1 := by
    filter_upwards [h, hhτ, hnull] with t h1 h2 h3
    rw [hτ t] at h2
    have h4 : ((G t + G (τ t) : ℝ) : 𝕋) = 0 := by rw [AddCircle.coe_add, h1, h2, add_neg_cancel]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h4
    simp only [zsmul_eq_mul, mul_one] at hm
    have ha := h01 t; have hb := h01 (τ t)
    have hm0 : (0 : ℝ) ≤ m := by rw [hm]; linarith [ha.1, hb.1]
    have hm2 : (m : ℝ) ≤ 2 := by rw [hm]; linarith [ha.2, hb.2]
    have hm0' : 0 ≤ m := by exact_mod_cast hm0
    have hm2' : m ≤ 2 := by exact_mod_cast hm2
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exfalso; apply h3
      have : G t = 0 := by simp at hm; linarith [ha.1, hb.1]
      rw [← h1, this]; simp
    · simp at hm; linarith
    · exfalso; apply h3
      have : G t = 1 := by push_cast at hm; linarith [ha.2, hb.2]
      rw [← h1, this]; exact (AddCircle.coe_eq_zero_iff 1).2 ⟨1, by simp⟩
  have hint : Integrable G := Integrable.mono' (integrable_const (1 : ℝ)) hG.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (h01 t).1]; exact (h01 t).2)
  have hτint : ∫ t, G (τ t) = ∫ t, G t := by
    rw [← integral_map hτmp.measurable.aemeasurable
      (by rw [hτmp.map_eq]; exact hint.aestronglyMeasurable), hτmp.map_eq]
  have hint2 : Integrable fun t => G (τ t) := (hτmp.integrable_comp hint.aestronglyMeasurable).2 hint
  have htot : ∫ t, (G t + G (τ t)) = 1 := by
    rw [integral_congr_ae hsum]; simp
  rw [integral_add hint hint2, hτint] at htot
  linarith

end BridgePlan.Circ
