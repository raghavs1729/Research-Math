import P.Bridge.Windows.Remote9

/-!
# Remote points, case B1: `RemoteStmtB1` proved

Exterior case, sides containing the `χ`-bands `(0, s/2) ∪ (1/4 + s/2, 1/2)`, `s = t - 1/2 ∉ [1/6, 1/3]`.
By `lift_B`, `θ(q - κ) ∈ {0} ∪ [s, 1/4 + s/2] ∪ [1/2 + s/2, 1/2 + s]`, which is `Jset (2s)`; for
`s > 1/3` take `ψ = χ`, `a = 2s`; for `s < 1/6` take `ψ = -χ`, `a = 1 - 2s` (w5's reflection
`x ↦ 2 - x`). In both cases `2ψ q ≡ 1 + a` and the remote point `θ(q - κ) = 0` is excluded by
`to_master`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq}

lemma negc (χ : ContinuousAddMonoidHom Amb 𝕋) (x : Amb) : (-χ) x = -χ x := rfl

lemma jB_Jset {s f : ℝ} (hJ : f = 0 ∨ f ∈ Icc s (1 / 4 + s / 2) ∨ f ∈ Icc (1 / 2 + s / 2) (1 / 2 + s)) :
    ((f : ℝ) : 𝕋) ∈ Jset (2 * s) := by
  rcases hJ with h | h | h
  · exact ⟨0, Or.inl (Or.inl rfl), by rw [h]⟩
  · exact ⟨f, Or.inl (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩), rfl⟩
  · exact ⟨f, Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩, rfl⟩

lemma jB_Jset_neg {s f : ℝ} (hJ : f = 0 ∨ f ∈ Icc s (1 / 4 + s / 2) ∨ f ∈ Icc (1 / 2 + s / 2) (1 / 2 + s)) :
    -((f : ℝ) : 𝕋) ∈ Jset (1 - 2 * s) := by
  rcases hJ with h | h | h
  · exact ⟨0, Or.inl (Or.inl rfl), by rw [h]; simp⟩
  · refine ⟨1 - f, Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩, ?_⟩
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
  · refine ⟨1 - f, Or.inl (Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩), ?_⟩
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]

/-- **The remote statement of case B1** (w5 4.7, grid part). -/
theorem remoteStmtB1 : RemoteStmtB1 F := by
  intro hG hα χ X Y Z KX KY KZ uX uY uZ q D hL ht hs hbands hrem
  set s := theta χ q - 1 / 2 with hsdef
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 / 2 := by have := theta_lt_one χ q; linarith
  have hsurj := D.surj
  obtain ⟨hKXG, hKYG, hKZG⟩ := hL.K_sub hα
  have hz : ∀ {K : Set Amb}, K ⊆ hG.L.G → ∀ κ ∈ K, q - κ ∈ hG.L.G := fun hK κ hκ =>
    hG.L.G.sub_mem D.qG (hK hκ)
  have bX := hbands X (by simp)
  have bY := hbands Y (by simp)
  have bZ := hbands Z (by simp)
  have JX : ∀ κ ∈ KX, theta χ (q - κ) = 0 ∨ theta χ (q - κ) ∈ Icc s (1 / 4 + s / 2) ∨
      theta χ (q - κ) ∈ Icc (1 / 2 + s / 2) (1 / 2 + s) := fun κ hκ =>
    lift_B hsurj hs0 hs1 bY bZ (hz hKXG κ hκ)
      (by rintro ⟨y, hy, z, hz', hyz⟩
          apply D.TXY κ hκ y (gint_subset hy)
          have : q - (κ + y) = z := by
            calc q - (κ + y) = (q - κ) - y := by abel
              _ = (y + z) - y := by rw [← show y + z = q - κ from hyz]
              _ = z := by abel
          rw [this]; exact hz')
  have JY : ∀ κ ∈ KY, theta χ (q - κ) = 0 ∨ theta χ (q - κ) ∈ Icc s (1 / 4 + s / 2) ∨
      theta χ (q - κ) ∈ Icc (1 / 2 + s / 2) (1 / 2 + s) := fun κ hκ =>
    lift_B hsurj hs0 hs1 bX bZ (hz hKYG κ hκ)
      (by rintro ⟨x, hx, z, hz', hxz⟩
          apply D.TYX κ hκ x (gint_subset hx)
          have : q - (κ + x) = z := by
            calc q - (κ + x) = (q - κ) - x := by abel
              _ = (x + z) - x := by rw [← show x + z = q - κ from hxz]
              _ = z := by abel
          rw [this]; exact hz')
  have JZ : ∀ κ ∈ KZ, theta χ (q - κ) = 0 ∨ theta χ (q - κ) ∈ Icc s (1 / 4 + s / 2) ∨
      theta χ (q - κ) ∈ Icc (1 / 2 + s / 2) (1 / 2 + s) := fun κ hκ =>
    lift_B hsurj hs0 hs1 bX bY (hz hKZG κ hκ)
      (by rintro ⟨x, hx, y, hy, hxy⟩
          apply D.TZY κ hκ y (gint_subset hy)
          have : q - (κ + y) = x := by
            calc q - (κ + y) = (q - κ) - y := by abel
              _ = (x + y) - y := by rw [← show x + y = q - κ from hxy]
              _ = x := by abel
          rw [this]; exact hx)
  obtain ⟨g₀, hg₀, hχg₀⟩ := hsurj ((1 / 2 : ℝ) : 𝕋)
  have hnt : ∃ g ∈ hG.L.G, χ g ≠ 0 := ⟨g₀, hg₀, by rw [hχg₀]; exact half_ne_zero⟩
  have hnt' : ∃ g ∈ hG.L.G, (-χ) g ≠ 0 := ⟨g₀, hg₀, by
    rw [negc, hχg₀, neg_ne_zero]; exact half_ne_zero⟩
  have hq2 : (2 : ℕ) • χ q = (((1 + 2 * s : ℝ)) : 𝕋) := by
    rw [chi_eq_theta χ q, ← AddCircle.coe_nsmul]; congr 1; rw [hsdef]; push_cast; ring
  obtain ⟨κ₀, hκ₀, he₀⟩ := hrem
  have rem : ∀ ψ : ContinuousAddMonoidHom Amb 𝕋, ψ (q - κ₀) = 0 →
      ∃ κ, (κ ∈ KX ∧ ψ (q - κ) = 0) ∨ (κ ∈ KY ∧ ψ (q - κ) = 0) ∨ (κ ∈ KZ ∧ ψ (q - κ) = 0) := by
    intro ψ hψ
    rcases hκ₀ with h | h | h
    · exact ⟨κ₀, Or.inl ⟨h, hψ⟩⟩
    · exact ⟨κ₀, Or.inr (Or.inl ⟨h, hψ⟩)⟩
    · exact ⟨κ₀, Or.inr (Or.inr ⟨h, hψ⟩)⟩
  have hχ0 : χ (q - κ₀) = 0 := by rw [chi_eq_theta χ, he₀, AddCircle.coe_zero]
  rcases hs with hs6 | hs3
  · -- `s < 1/6`: the reflected character
    refine D.to_master hL (-χ) hnt' (a := 1 - 2 * s) (by linarith) (by linarith) 0 0 0
      (fun κ hκ => by
        rw [sub_zero, negc, chi_eq_theta χ]; exact jB_Jset_neg (JX κ hκ))
      (fun κ hκ => by
        rw [sub_zero, negc, chi_eq_theta χ]; exact jB_Jset_neg (JY κ hκ))
      (fun κ hκ => by
        rw [sub_zero, negc, chi_eq_theta χ]; exact jB_Jset_neg (JZ κ hκ))
      ?_ (rem _ (by rw [negc, hχ0, neg_zero]))
    rw [negc, smul_neg, hq2, zero_add, zero_add, zero_add,
      ← AddCircle.coe_neg]
    exact (coe_eq_coe_iff _ _).2 ⟨-3, by push_cast; ring⟩
  · -- `s > 1/3`
    refine D.to_master hL χ hnt (a := 2 * s) (by linarith) (by linarith) 0 0 0
      (fun κ hκ => by rw [sub_zero, chi_eq_theta χ]; exact jB_Jset (JX κ hκ))
      (fun κ hκ => by rw [sub_zero, chi_eq_theta χ]; exact jB_Jset (JY κ hκ))
      (fun κ hκ => by rw [sub_zero, chi_eq_theta χ]; exact jB_Jset (JZ κ hκ))
      ?_ (rem _ hχ0)
    rw [hq2, zero_add, zero_add, zero_add]

end BridgePlan.Windows
