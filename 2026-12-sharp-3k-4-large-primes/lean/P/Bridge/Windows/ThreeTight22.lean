import P.Bridge.Windows.ThreeTight21

/-!
# Three tight cores, case B1: the bands of full parts (w5 Step 9)

`Profile.Hyp.zero_init`: a zero interval forces zero mass on the whole initial segment up to it.
`band_low_of_full`: a full exterior lower part contains `G ∩ θ⁻¹ (0, s/2)`; `band_up_of_full`: a full
upper part contains `G ∩ θ⁻¹ (1/4 + s/2, 1/2)` (full slices are dense there, by the monotone profile
and the mass; then closedness and the open map `χ`).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

namespace Profile.Hyp

variable {m : ℝ → ℝ → ℝ} {D : ℝ} (H : Profile.Hyp m D)
include H

/-- **Zero on an interval ⇒ zero on the initial segment up to it.** -/
theorem zero_init {y ℓ : ℝ} (hy : 0 ≤ y) (hℓ : 0 < ℓ) (hyD : y + ℓ ≤ D) (hz : m y (y + ℓ) = 0) :
    m 0 (y + ℓ) = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((y + ℓ) / ℓ)
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos (by linarith) hℓ) hn
  set h := (y + ℓ) / n with hh
  have hh0 : 0 < h := div_pos (by linarith) hn0
  have hhℓ : h ≤ ℓ := by
    rw [hh, div_le_iff₀ hn0]; rw [div_lt_iff₀ hℓ] at hn; linarith
  have hnh : (n : ℝ) * h = y + ℓ := by rw [hh]; field_simp
  have htele := H.tele le_rfl hh0.le n (by rw [zero_add, hnh]; exact hyD)
  rw [zero_add, hnh] at htele
  have hle : ∀ k ∈ Finset.range n, m (0 + k * h) (0 + (k + 1) * h) ≤ 0 := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    -- the piece is dominated by the terminal piece of length `h`, inside `[y, y + ℓ]`
    have h1 := H.mono' (a := k * h) (b := y + ℓ - h) (h := h) (by positivity) (by nlinarith) hh0
      (by linarith)
    have h2 := H.add y (y + ℓ - h) (y + ℓ) hy (by linarith) (by linarith) hyD
    have h3 := H.nn y (y + ℓ - h) hy (by linarith) (by linarith)
    simp only [zero_add, add_mul, one_mul, sub_add_cancel] at h1 ⊢
    linarith
  have hsum := Finset.sum_le_sum hle
  simp only [Finset.sum_const_zero] at hsum
  rw [htele] at hsum
  exact le_antisymm hsum (H.nn 0 (y + ℓ) le_rfl (by linarith) hyD)

end Profile.Hyp

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

/-- Points over phases where full slices are dense belong to a closed set. -/
lemma mem_of_dense_full (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb} (hP : IsClosed P)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1)
    (hdense : ∀ a b, α ≤ a → a < b → b ≤ β → ∃ g ∈ hG.L.G, theta χ g ∈ Ioo a b ∧
      fibre (kerIn hG.L.G χ) g P = univ) :
    ∀ x ∈ hG.L.G, theta χ x ∈ Ioo α β → x ∈ P := by
  intro x hx hθ
  rw [← hP.closure_eq, mem_closure_iff]
  intro U hU hxU
  have hn := exists_near' hsurj hx hU hxU
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hn
  set a := max α (theta χ x - δ / 2) with ha
  set b := min β (theta χ x + δ / 2) with hb
  have hab : a < b := by
    rw [ha, hb]; apply max_lt <;> apply lt_min <;> linarith [hθ.1, hθ.2]
  obtain ⟨g, hg, hgθ, hfull⟩ := hdense a b (le_max_left _ _) hab (min_le_left _ _)
  have hga : theta χ x - δ / 2 ≤ a := le_max_right _ _
  have hgb : b ≤ theta χ x + δ / 2 := min_le_right _ _
  obtain ⟨y, ⟨hyU, hyG⟩, hχy⟩ := hball (y := theta χ g) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hgθ.1, hgθ.2])
  -- `y` is in the coset of `g`, whose slice is everything
  have hk : y - g ∈ kerIn hG.L.G χ := by
    refine ⟨hG.L.G.sub_mem hyG hg, ?_⟩
    show χ (y - g) = 0
    rw [map_sub, hχy, chi_eq_theta χ g, sub_self]
  have : (⟨y - g, hk⟩ : kerIn hG.L.G χ) ∈ fibre (kerIn hG.L.G χ) g P := by rw [hfull]; trivial
  refine ⟨y, hyU, ?_⟩
  have h' : g + (y - g) ∈ P := this
  rwa [add_sub_cancel] at h'

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- No full slice over `(a,b)`: zero mass there. -/
lemma zero_of_no_full {P : Set Amb} (hP : IsClosed P) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1)
    (hF : ∀ g ∈ hG.L.G, theta χ g ∈ Ioo a b → ∀ γ, γ ∈ CptGrp.stab (fibre (kerIn hG.L.G χ) g P))
    (hno : ¬ ∃ g ∈ hG.L.G, theta χ g ∈ Ioo a b ∧ fibre (kerIn hG.L.G χ) g P = univ) :
    hm hG χ P (Icc a b) = 0 := by
  push_neg at hno
  have hc : ∀ g ∈ hG.L.G, theta χ g ∈ Ioo a b →
      haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P) ≤ ENNReal.ofReal 0 := by
    intro g hg hθ
    rcases (fibre (kerIn hG.L.G χ) g P).eq_empty_or_nonempty with he | ⟨f₀, hf₀⟩
    · rw [he, measure_empty]; exact bot_le
    · exact absurd (CptGrp.full_of_stab_top (hF g hg hθ) hf₀) (hno g hg hθ)
  have := cmp_le_real D.surj hP.measurableSet measurableSet_Ioo
    (fun x hx => ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩) le_rfl (E := Ioo a b) hc
  rw [zero_mul] at this
  rw [← hm_Ioo_eq_Icc hG D.surj P hP.measurableSet hab]
  unfold hm; rw [inter_comm]
  exact le_antisymm this measureReal_nonneg

/-- **A full exterior lower part contains the band over `(0, s/2)`.** -/
theorem band_low_of_full (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP)
    (hNreg : N ⊆ closure (gint hG.L.G N)) (hNb : ∀ x ∈ N, theta χ x ∈ Icc 0 (1 / 2))
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L) {u : Amb} (hu : u ∈ N)
    (huθ : theta χ u = 1 / 2)
    (hmP : hm hG χ P (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hmL : hm hG χ L (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hfull : FullL (hG := hG) (χ := χ) q P) :
    ∀ x ∈ hG.L.G, theta χ x ∈ Ioo 0 ((theta χ q - 1 / 2) / 2) → x ∈ P := by
  have hH := D.hyp_low_ext ht hP hL hPG hNG hPK hNreg hNb hLn hT hu huθ hmP hmL
  set s := theta χ q - 1 / 2 with hs
  have h1 := theta_lt_one χ q
  refine mem_of_dense_full D.surj hP le_rfl (by linarith) fun a b ha hab hb => ?_
  by_contra hno
  have h0 := D.zero_of_no_full hP ha hab (by linarith)
    (fun g hg hθ => hfull g hg ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hno
  have hz := hH.zero_init (y := s - b) (ℓ := b - a) (by linarith) (by linarith) (by linarith)
    (by rw [show s - b + (b - a) = s - a by ring, show s - (s - a) = a by ring,
      show s - (s - b) = b by ring]; exact h0)
  rw [show s - b + (b - a) = s - a by ring, show s - (s - a) = a by ring, sub_zero] at hz
  have hsplit := hm_Icc_split hG D.surj P hP.measurableSet (a := 0) (b := a) (c := s) ha (by linarith)
  have hle := hm_le_len' hG D.surj P (a := 0) (b := a) le_rfl ha (by linarith)
  linarith

/-- **A full exterior upper part contains the band over `(1/4 + s/2, 1/2)`.** -/
theorem band_up_of_full (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP) (hN0 : (0 : Amb) ∈ N)
    (hNreg : N ⊆ closure (gint hG.L.G N)) (hNb : ∀ x ∈ N, theta χ x ∈ Icc 0 (1 / 2))
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hmL : hm hG χ L (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hfull : FullU (hG := hG) (χ := χ) q P) :
    ∀ x ∈ hG.L.G, theta χ x ∈ Ioo (1 / 4 + (theta χ q - 1 / 2) / 2) (1 / 2) → x ∈ P := by
  have hH := D.hyp_up_ext ht hP hL hPG hNG hPK hN0 hNreg hNb hLn hT hmP hmL
  set s := theta χ q - 1 / 2 with hs
  have h1 := theta_lt_one χ q
  refine mem_of_dense_full D.surj hP (by linarith) (by norm_num) fun a b ha hab hb => ?_
  by_contra hno
  have h0 := D.zero_of_no_full hP (by linarith) hab (by linarith)
    (fun g hg hθ => hfull g hg ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hno
  have hz := hH.zero_init (y := a - s) (ℓ := b - a) (by linarith) (by linarith) (by linarith)
    (by rw [show a - s + (b - a) = b - s by ring, show s + (a - s) = a by ring,
      show s + (b - s) = b by ring]; exact h0)
  rw [show a - s + (b - a) = b - s by ring, add_zero, show s + (b - s) = b by ring] at hz
  have hsplit := hm_Icc_split hG D.surj P hP.measurableSet (a := s) (b := b) (c := 1 / 2)
    (by linarith) hb
  have hle := hm_le_len' hG D.surj P (a := b) (b := 1 / 2) (by linarith) hb (by norm_num)
  linarith

end T3Data

end BridgePlan.Windows
