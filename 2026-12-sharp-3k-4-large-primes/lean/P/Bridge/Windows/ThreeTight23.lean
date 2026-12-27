import P.Bridge.Windows.ThreeTight22

/-!
# Three tight cores, case B1: the common shape with `χ` (w5 Step 9 and 4.7, continuous part)

`lift_B`: with all sides containing `G ∩ θ⁻¹ ((0,s/2) ∪ (1/4+s/2, 1/2))`, an avoided sum `z` has
`θ z ∈ {0} ∪ [s, 1/4+s/2] ∪ [1/2+s/2, 1/2+s]`. `window_of_lifts'`: windows from lifts in
`[α, α+1/2]`. `windows_B`: `χ` puts the traces in closed semicircles unless some `χ(q - κ) = 0` (remote
point), and `3χ` does when `s ∈ [1/6, 1/3]`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- **Windows from lifts in `[α, α + 1/2]`.** -/
lemma window_of_lifts' (ρ : ContinuousAddMonoidHom Amb 𝕋) {K : Set Amb} {q : Amb} {α : ℝ}
    (h : ∀ κ ∈ K, ∃ s ∈ Icc α (α + 1 / 2), ρ (q - κ) = (s : 𝕋)) : InWindow (ρ '' K) (1 / 2) := by
  refine ⟨lift (ρ q) - α - 1 / 2, ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  obtain ⟨s, hs, hse⟩ := h κ hκ
  refine ⟨lift (ρ q) - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  have : ρ κ = ρ q - ρ (q - κ) := by rw [map_sub]; abel
  rw [this, hse, AddCircle.coe_sub, coe_lift]

/-- **Lifts of avoided sums for `χ`-bands.** -/
theorem lift_B (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P₁ P₂ : Set Amb} {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1 / 2)
    (h₁ : ∀ x ∈ hG.L.G, theta χ x ∈ Ioo 0 (s / 2) ∪ Ioo (1 / 4 + s / 2) (1 / 2) → x ∈ P₁)
    (h₂ : ∀ x ∈ hG.L.G, theta χ x ∈ Ioo 0 (s / 2) ∪ Ioo (1 / 4 + s / 2) (1 / 2) → x ∈ P₂)
    {z : Amb} (hz : z ∈ hG.L.G) (hnot : z ∉ gint hG.L.G P₁ + gint hG.L.G P₂) :
    theta χ z = 0 ∨ theta χ z ∈ Icc s (1 / 4 + s / 2) ∨ theta χ z ∈ Icc (1 / 2 + s / 2) (1 / 2 + s) := by
  set f := theta χ z with hf
  have hf0 := theta_nonneg χ z
  have hf1 := theta_lt_one χ z
  set O : Set ℝ := Ioo 0 (s / 2) ∪ Ioo (1 / 4 + s / 2) (1 / 2) with hO
  have hOo : IsOpen (theta χ ⁻¹' O) := isOpen_theta_preimage χ
    (union_subset (fun r hr => ⟨hr.1, by linarith [hr.2]⟩) (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩))
    (isOpen_Ioo.union isOpen_Ioo)
  have hgint : ∀ {P : Set Amb}, (∀ x ∈ hG.L.G, theta χ x ∈ O → x ∈ P) →
      ∀ x ∈ hG.L.G, theta χ x ∈ O → x ∈ gint hG.L.G P := fun {P} hP x hx hxO =>
    ⟨hx, theta χ ⁻¹' O, hOo, hxO, fun y ⟨hyO, hyG⟩ => hP y hyG hyO⟩
  -- decompose `z = x + (z - x)` with both phases in `O`
  have key : ∀ r₁ r₂ : ℝ, r₁ ∈ O → r₂ ∈ O → r₁ + r₂ = f → False := by
    intro r₁ r₂ h1 h2 h12
    obtain ⟨x, hx, hχx⟩ := hsurj ((r₁ : ℝ) : 𝕋)
    have hr₁ : 0 < r₁ ∧ r₁ < 1 := by rcases h1 with h | h <;> constructor <;> linarith [h.1, h.2]
    have hr₂ : 0 < r₂ ∧ r₂ < 1 := by rcases h2 with h | h <;> constructor <;> linarith [h.1, h.2]
    have hθx : theta χ x = r₁ := theta_eq_of_chi χ hr₁.1.le hr₁.2 hχx
    have hθy : theta χ (z - x) = r₂ := by
      apply theta_eq_of_chi χ hr₂.1.le hr₂.2
      rw [map_sub, hχx, chi_eq_theta χ z, ← hf, ← AddCircle.coe_sub, ← h12]; congr 1; ring
    apply hnot
    refine ⟨x, hgint h₁ x hx (hθx ▸ h1), z - x,
      hgint h₂ (z - x) (hG.L.G.sub_mem hz hx) (hθy ▸ h2), by abel⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨hn0, hn1, hn2⟩ := hcon
  have hfpos : 0 < f := lt_of_le_of_ne hf0 (Ne.symm hn0)
  rcases lt_or_ge f s with h | h
  · exact key (f / 2) (f / 2) (Or.inl ⟨by linarith, by linarith⟩) (Or.inl ⟨by linarith, by linarith⟩)
      (by ring)
  · have h' : 1 / 4 + s / 2 < f := by
      by_contra h''; push_neg at h''; exact hn1 ⟨h, h''⟩
    rcases lt_or_ge f (1 / 2 + s / 2) with h2 | h2
    · set e := f - 1 / 4 - s / 2 with he
      have he0 : 0 < e := by linarith
      have he1 : e < 1 / 4 := by linarith
      refine key (2 * s * e) (f - 2 * s * e) (Or.inl ⟨by positivity, by nlinarith⟩)
        (Or.inr ⟨by nlinarith, by nlinarith⟩) (by ring)
    · have h3 : 1 / 2 + s < f := by
        by_contra h''; push_neg at h''; exact hn2 ⟨h2, h''⟩
      exact key (f / 2) (f / 2) (Or.inr ⟨by linarith, by linarith⟩) (Or.inr ⟨by linarith, by linarith⟩)
        (by ring)

end BridgePlan.Windows
