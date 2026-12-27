import P.Bridge.Windows.TwoTight1

/-!
# "At least two tight sides", third cover `c < 1/2`: w5 Step 1

`step1_tt`: a set `Q` over `[0,1/2]` that, with the points of a tight set `R` (`0`, `u` over `1/2`,
points of arbitrarily small phase and of phase arbitrarily close to `1/2`), avoids `q - int Z`
(`Z` over `[0,c]`, `c < 1/2`, `t = θ q`), forces `0 ≤ t ≤ c`, and then `Q ⊇ [t, t + 1/2 - c]*`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

variable {F : FailSeq} (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- Phase of a difference. -/
lemma theta_sub' (a b : Amb) :
    (theta χ b ≤ theta χ a ∧ theta χ (a - b) = theta χ a - theta χ b) ∨
      (theta χ a < theta χ b ∧ theta χ (a - b) = theta χ a - theta χ b + 1) := by
  by_cases h : theta χ b ≤ theta χ a
  · exact Or.inl ⟨h, theta_sub χ h⟩
  · push_neg at h
    refine Or.inr ⟨h, ?_⟩
    apply theta_eq_of_chi χ (by linarith [theta_lt_one χ b, theta_nonneg χ a])
      (by linarith [theta_nonneg χ b])
    rw [map_sub, chi_eq_theta χ a, chi_eq_theta χ b, coe_add_one', AddCircle.coe_sub]

/-- Points of a set near a point of phase `1/2`, of phase just below `1/2`. -/
lemma near_half (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {R : Set Amb} {u : Amb} (hu : u ∈ R)
    (huθ : theta χ u = 1 / 2) (hRcl : R ⊆ closure (gint hG.L.G R))
    (hband : gint hG.L.G R ⊆ theta χ ⁻¹' Ioo 0 (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ gint hG.L.G R, theta χ y ∈ Ioo (1 / 2 - ε) (1 / 2) := by
  set ε' := min ε (1 / 4)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hV : IsOpen (χ ⁻¹' (((↑) : ℝ → 𝕋) '' Ioo (1 / 2 - ε') (1 / 2 + ε'))) :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage χ.continuous
  have huV : u ∈ χ ⁻¹' (((↑) : ℝ → 𝕋) '' Ioo (1 / 2 - ε') (1 / 2 + ε')) :=
    ⟨1 / 2, ⟨by linarith, by linarith⟩, by rw [chi_eq_theta χ u, huθ]⟩
  obtain ⟨y, ⟨s, hs, hsy⟩, hy⟩ := mem_closure_iff.1 (hRcl hu) _ hV huV
  have hyb := hband hy
  have h1 := min_le_left ε (1 / 4)
  have h2 := min_le_right ε (1 / 4)
  have : theta χ y = s := theta_eq_of_chi χ (by linarith [hs.1]) (by linarith [hs.2]) hsy.symm
  exact ⟨y, hy, by rw [this]; linarith [hs.1], hyb.2⟩

variable (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
include hsurj

/-- **w5 Step 1** (two tight sides, `c < 1/2`). -/
theorem step1_tt {Q R Z : Set Amb} {u q : Amb} {c : ℝ}
    (hQG : Q ⊆ hG.L.G) (hQcl : IsClosed Q) (hQm : Measure.real (hG.L.μ : Measure Amb) Q = 1 / 4)
    (hQb : ∀ y ∈ Q, theta χ y ∈ Icc 0 (1 / 2))
    (hR0 : (0 : Amb) ∈ R) (huR : u ∈ R) (huG : u ∈ hG.L.G) (huθ : theta χ u = 1 / 2)
    (hsmall : ∀ ε > 0, ∃ y ∈ R, theta χ y ∈ Ioo 0 ε)
    (hbig : ∀ ε > 0, ∃ y ∈ R, theta χ y ∈ Ioo (1 / 2 - ε) (1 / 2))
    (hRG : R ⊆ hG.L.G)
    (hZcl : IsClosed Z) (hZm : Measure.real (hG.L.μ : Measure Amb) (gint hG.L.G Z) = 1 / 4)
    (hZb : ∀ z ∈ Z, theta χ z ∈ Icc 0 c) (hc0 : 0 ≤ c) (hc : c < 1 / 2) (hqG : q ∈ hG.L.G)
    (hT : ∀ a ∈ Q, ∀ b ∈ R, q - (a + b) ∉ gint hG.L.G Z) :
    theta χ q ≤ c ∧ ∀ p ∈ hG.L.G, theta χ p ∈ Icc (theta χ q) (theta χ q + 1 / 2 - c) → p ∈ Q := by
  set t := theta χ q with ht
  set W := (fun x => q - x) ⁻¹' Z
  have hgW : gint hG.L.G W = (fun x => q - x) ⁻¹' gint hG.L.G Z := gint_reflect hqG
  have hWm : Measure.real (hG.L.μ : Measure Amb) (gint hG.L.G W) = 1 / 4 := by
    rw [hgW, measureReal_def, measure_reflect hG (measurableSet_gint hG.L.closed) hqG,
      ← measureReal_def, hZm]
  have hWcl : IsClosed W := hZcl.preimage (continuous_const.sub continuous_id)
  have hWJ : ∀ w ∈ W, χ w ∈ arc (t - c) c := by
    intro w hw
    have hb := hZb _ hw
    refine ⟨t - theta χ (q - w), ⟨by linarith [hb.2], by linarith [hb.1]⟩, ?_⟩
    rw [AddCircle.coe_sub, ← chi_eq_theta, ← chi_eq_theta, ← map_sub, sub_sub_cancel]
  have hfill := fill_half hG hsurj hQG hQcl hQm hQb hWcl hWm hc0 hc hWJ huG huθ (fun y hy =>
    ⟨by rw [hgW]; simpa using hT y hy 0 hR0, by rw [hgW]; exact hT y hy u huR⟩)
  -- a criterion: phases outside `[0,c]` for `q - p`
  have notZ : ∀ p : Amb, (theta χ p ≤ t → c < t - theta χ p) → (t < theta χ p → c < t - theta χ p + 1) →
      q - p ∉ gint hG.L.G Z := by
    intro p h1 h2 hp
    have hb := hZb _ (gint_subset hp)
    rcases theta_sub' (χ := χ) q p with ⟨h, e⟩ | ⟨h, e⟩
    · rw [e] at hb; linarith [h1 h, hb.2]
    · rw [e] at hb; linarith [h2 h, hb.2]
  have fillQ : ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (1 / 2) → q - p ∉ gint hG.L.G Z →
      q - (p + u) ∉ gint hG.L.G Z → p ∈ Q := by
    intro p hp hpθ h1 h2
    exact hfill p hp hpθ (by rw [hgW]; exact h1) (by rw [hgW]; exact h2)
  have hθu : ∀ p : Amb, theta χ p < 1 / 2 → theta χ (p + u) = theta χ p + 1 / 2 := fun p hp => by
    rw [theta_add χ (by rw [huθ]; linarith), huθ]
  have ht0 := theta_nonneg χ q
  have ht1 := theta_lt_one χ q
  have htc : t ≤ c := by
    by_contra htc; push_neg at htc
    obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℝ, l₀ = max 0 (t - 1 / 2) := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (1 / 2) (t - c) := ⟨_, rfl⟩
    have hl1 : 0 ≤ l₀ := hl₀ ▸ le_max_left _ _
    have hl2 : t - 1 / 2 ≤ l₀ := hl₀ ▸ le_max_right _ _
    have hm1 : m ≤ 1 / 2 := hm ▸ min_le_left _ _
    have hm2 : m ≤ t - c := hm ▸ min_le_right _ _
    have hl₀m : l₀ < m := by
      rw [hl₀, hm]; apply max_lt <;> apply lt_min <;> linarith
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (l₀ + m) / 2 := ⟨_, rfl⟩
    obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = (m - l₀) / 4 := ⟨_, rfl⟩
    have hδ : 0 < δ := by linarith
    have cc : ∀ p : Amb, theta χ p ∈ Ioo 0 (v + δ) → q - p ∉ gint hG.L.G Z := by
      intro p hp
      apply notZ p
      · intro h; linarith [hp.2]
      · intro h; linarith [hp.2]
    have bb : ∀ p : Amb, theta χ p ∈ Ioo (v - δ) (1 / 2) → q - (p + u) ∉ gint hG.L.G Z := by
      intro p hp
      have e := hθu p hp.2
      apply notZ (p + u)
      · intro h; rw [e] at h; linarith [hp.1]
      · intro h; rw [e]; linarith [hp.2]
    have hband0 : ∀ p ∈ hG.L.G, theta χ p ∈ Ioo (v - δ) (v + δ) → p ∈ Q := by
      intro p hp hpθ
      exact fillQ p hp ⟨by linarith [hpθ.1], by linarith [hpθ.2]⟩
        (cc p ⟨by linarith [hpθ.1], hpθ.2⟩) (bb p ⟨hpθ.1, by linarith [hpθ.2]⟩)
    -- upward propagation
    obtain ⟨y₀, hy₀R, hy₀θ⟩ := hsmall δ hδ
    set ε₀ := theta χ y₀ with hε₀
    have up : ∀ n : ℕ, ∀ p ∈ hG.L.G, theta χ p ∈ Ioo (v - δ) (min (v + δ + n * ε₀) (1 / 2)) →
        p ∈ Q := by
      intro n
      induction n with
      | zero =>
        intro p hp hpθ
        apply hband0 p hp ⟨hpθ.1, ?_⟩
        have h2 := hpθ.2
        simp only [Nat.cast_zero, zero_mul, add_zero] at h2
        exact lt_of_lt_of_le h2 (min_le_left _ _)
      | succ n ih =>
        intro p hp hpθ
        by_cases hlt : theta χ p < min (v + δ + n * ε₀) (1 / 2)
        · exact ih p hp ⟨hpθ.1, hlt⟩
        push_neg at hlt
        have hp2 : theta χ p < 1 / 2 := lt_of_lt_of_le hpθ.2 (min_le_right _ _)
        have hp3 : theta χ p < v + δ + (n + 1) * ε₀ := by
          have := lt_of_lt_of_le hpθ.2 (min_le_left _ _); push_cast at this; linarith
        have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
        have hmin : v + δ + n * ε₀ ≤ theta χ p := by
          rcases min_choice (v + δ + n * ε₀) (1 / 2) with h | h
          · rw [h] at hlt; exact hlt
          · rw [h] at hlt; linarith
        have hge : ε₀ ≤ theta χ p := by nlinarith [hy₀θ.1, hy₀θ.2]
        have hx : p - y₀ ∈ Q := by
          apply ih _ (hG.L.G.sub_mem hp (hRG hy₀R))
          rw [theta_sub χ hge]
          refine ⟨by nlinarith [hy₀θ.1, hy₀θ.2], lt_min (by linarith) (by linarith [hy₀θ.1])⟩
        exact fillQ p hp ⟨by nlinarith [hy₀θ.1, hy₀θ.2], hp2⟩
          (by rw [show p = (p - y₀) + y₀ by abel]; exact hT _ hx _ hy₀R)
          (bb p ⟨by nlinarith [hy₀θ.1, hy₀θ.2], hp2⟩)
    -- downward propagation
    obtain ⟨y₁, hy₁R, hy₁θ⟩ := hbig δ hδ
    set ε₁ := 1 / 2 - theta χ y₁ with hε₁
    have hε₁0 : 0 < ε₁ := by linarith [hy₁θ.2]
    have hε₁δ : ε₁ < δ := by linarith [hy₁θ.1]
    have down : ∀ n : ℕ, ∀ p ∈ hG.L.G, theta χ p ∈ Ioo (max (v - δ - n * ε₁) 0) (1 / 2) → p ∈ Q := by
      intro n
      induction n with
      | zero =>
        intro p hp hpθ
        have h1 := hpθ.1
        simp only [Nat.cast_zero, zero_mul, sub_zero] at h1
        obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε₀)
        apply up N p hp ⟨lt_of_le_of_lt (le_max_left _ _) h1, lt_min ?_ hpθ.2⟩
        have : 1 ≤ N * ε₀ := by rw [div_le_iff₀ hy₀θ.1] at hN; linarith
        linarith [hpθ.2]
      | succ n ih =>
        intro p hp hpθ
        by_cases hgt : max (v - δ - n * ε₁) 0 < theta χ p
        · exact ih p hp ⟨hgt, hpθ.2⟩
        push_neg at hgt
        have hp0 : 0 < theta χ p := lt_of_le_of_lt (le_max_right _ _) hpθ.1
        have hp1 : v - δ - (n + 1) * ε₁ < theta χ p := by
          have := lt_of_le_of_lt (le_max_left _ _) hpθ.1; push_cast at this; linarith
        have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
        have hpv : theta χ p ≤ v - δ - n * ε₁ := by
          rcases max_choice (v - δ - n * ε₁) 0 with h | h
          · rw [h] at hgt; exact hgt
          · rw [h] at hgt; linarith
        have hp2 : theta χ p < 1 / 2 := hpθ.2
        set s := p + u
        have hsθ : theta χ s = theta χ p + 1 / 2 := hθu p hp2
        have hx : s - y₁ ∈ Q := by
          apply ih _ (hG.L.G.sub_mem (hG.L.G.add_mem hp huG) (hRG hy₁R))
          rw [theta_sub χ (by rw [hsθ]; linarith [hy₁θ.2]), hsθ]
          refine ⟨max_lt (by nlinarith) (by linarith), by nlinarith⟩
        exact fillQ p hp ⟨hp0, hp2⟩ (cc p ⟨hp0, by nlinarith⟩)
          (by have h := hT _ hx _ hy₁R; rwa [sub_add_cancel] at h)
    -- contradiction: `Q ⊇ (0,1/2)`
    obtain ⟨N, hN⟩ := exists_nat_ge ((v - δ) / ε₁)
    have hall : ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (1 / 2) → p ∈ Q := by
      intro p hp hpθ
      apply down N p hp ⟨max_lt ?_ hpθ.1, hpθ.2⟩
      have : v - δ ≤ N * ε₁ := by rw [div_le_iff₀ hε₁0] at hN; linarith
      linarith [hpθ.1]
    have hle : Measure.real (hG.L.μ : Measure Amb) ((hG.L.G : Set Amb) ∩ theta χ ⁻¹' Ioo 0 (1 / 2)) ≤
        Measure.real (hG.L.μ : Measure Amb) Q :=
      measureReal_mono (fun x hx => hall x hx.1 hx.2) (measure_ne_top _ _)
    rw [measureReal_G_inter hG, measureReal_theta_Ioo hG hsurj le_rfl (by norm_num), hQm] at hle
    norm_num at hle
  refine ⟨htc, ?_⟩
  intro p hp hpθ
  apply closed_band_of_null hG hsurj hQcl ht0 (by linarith) (by linarith) _ p hp hpθ
  refine measure_mono_null (fun x hx => ?_) (measure_G_compl hG)
  intro hxG
  apply hx.2
  have hxθ : theta χ x ∈ Ioo t (t + 1 / 2 - c) := hx.1
  apply fillQ x hxG ⟨by linarith [hxθ.1], by linarith [hxθ.2]⟩
  · apply notZ x
    · intro h; linarith [hxθ.1]
    · intro h; linarith [hxθ.2]
  · have e := hθu x (by linarith [hxθ.2])
    apply notZ (x + u)
    · intro h; rw [e] at h; linarith [hxθ.1]
    · intro h; rw [e]; linarith [hxθ.2]

end BridgePlan.Windows
