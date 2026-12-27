import P.Bridge.Windows.Remote8

/-!
# Remote points, case A: `RemoteStmt` proved

Interior case `0 < t < 1/6`, all sides `ψ⁻¹(v₀ + (0, t/2)) ∪ ψ⁻¹(v₀ + 1/2 + (t/2, 1/4))`. The lifts of
`ψ(q - κ)` lie in `{0, t} ∪ [1/2, 1/2 + t/2] ∪ [3/4 + t/2, 1)` (`lift_J`), so `ψ(q - κ) - t ∈ Jset a`
with `a = 1 - 2t ∈ (2/3, 1)`, and `2ψ q = χ q = t ≡ 3t + (1 + a)`. A remote point `ψ(q - κ) = t` is
then excluded by `to_master` (the grids and the first correction).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq}

lemma coe_two : ((2 : ℝ) : 𝕋) = 0 := by
  rw [show (2 : ℝ) = (2 : ℕ) • (1 : ℝ) by norm_num, AddCircle.coe_nsmul, AddCircle.coe_period,
    nsmul_zero]

/-- The lifts of case A shifted by `t` lie in `Jset (1 - 2t)`. -/
lemma jA_Jset {t f : ℝ} (ht0 : 0 < t) (ht : t < 1 / 6) (hf1 : f < 1)
    (hJ : f = 0 ∨ f = t ∨ f ∈ Icc (1 / 2) (1 / 2 + t / 2) ∨ 3 / 4 + t / 2 ≤ f) :
    ((f : ℝ) : 𝕋) - ((t : ℝ) : 𝕋) ∈ Jset (1 - 2 * t) := by
  rcases hJ with h | h | h | h
  · refine ⟨1 - t, Or.inr ⟨by linarith, by linarith⟩, ?_⟩
    rw [h, AddCircle.coe_zero, zero_sub, show (1 - t : ℝ) = 1 + -t by ring, AddCircle.coe_add,
      AddCircle.coe_period, zero_add, AddCircle.coe_neg]
  · refine ⟨0, Or.inl (Or.inl rfl), ?_⟩
    rw [h, sub_self, AddCircle.coe_zero]
  · refine ⟨f - t, Or.inl (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩), ?_⟩
    rw [AddCircle.coe_sub]
  · refine ⟨f - t, Or.inr ⟨by linarith, by linarith⟩, ?_⟩
    rw [AddCircle.coe_sub]

/-- **The remote statement of case A** (w5 4.7, grid part). -/
theorem remoteStmt : RemoteStmt F := by
  intro hG hα χ X Y Z KX KY KZ uX uY uZ q D hL htpos h16 ψ hψ2 v₀ hv₀ hbands hrem
  set t := theta χ q with htdef
  have ht : t < 1 / 2 := by linarith
  have hsurj := D.surj
  have hψs := psi_surj hψ2 hsurj
  obtain ⟨hKXG, hKYG, hKZG⟩ := hL.K_sub hα
  set h : 𝕋 := ((1 / 2 : ℝ) : 𝕋) with hh
  have hv₀h : 2 • (v₀ + h) = 0 := by
    rw [smul_add, hv₀, zero_add, hh, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, AddCircle.coe_period]
  have hsub : ∀ {P : Set Amb}, LB (hG := hG) (χ := χ) P ψ v₀ t →
      UB (hG := hG) (χ := χ) P ψ (v₀ + h) t → (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcs2 v₀ t ⊆ P := by
    intro P hLP hUP x ⟨hx, hx'⟩
    rcases hx' with h1 | h2
    · exact LB_sub hψ2 hv₀ ht.le hLP ⟨hx, h1⟩
    · exact UB_sub hψ2 hv₀h htpos.le hUP ⟨hx, h2⟩
  have sX := hsub (hbands X (by simp)).1 (hbands X (by simp)).2
  have sY := hsub (hbands Y (by simp)).1 (hbands Y (by simp)).2
  have sZ := hsub (hbands Z (by simp)).1 (hbands Z (by simp)).2
  have hz : ∀ {K : Set Amb}, K ⊆ hG.L.G → ∀ κ ∈ K, q - κ ∈ hG.L.G := fun hK κ hκ =>
    hG.L.G.sub_mem D.qG (hK hκ)
  -- the three trace conditions
  have conv : ∀ κ : Amb, (lift (ψ (q - κ)) = 0 ∨ lift (ψ (q - κ)) = t ∨
      lift (ψ (q - κ)) ∈ Icc (1 / 2) (1 / 2 + t / 2) ∨ 3 / 4 + t / 2 ≤ lift (ψ (q - κ))) →
      ψ (q - κ) - ((t : ℝ) : 𝕋) ∈ Jset (1 - 2 * t) := by
    intro κ hJ
    have := jA_Jset htpos h16 (lift_lt_one _) hJ
    rwa [coe_lift] at this
  have JX : ∀ κ ∈ KX, ψ (q - κ) - ((t : ℝ) : 𝕋) ∈ Jset (1 - 2 * t) := fun κ hκ =>
    conv κ (lift_J hψs hv₀ htpos ht sY sZ (hz hKXG κ hκ)
      (by rintro ⟨y, hy, z, hz', hyz⟩
          apply D.TXY κ hκ y (gint_subset hy)
          have : q - (κ + y) = z := by
            calc q - (κ + y) = (q - κ) - y := by abel
              _ = (y + z) - y := by rw [← show y + z = q - κ from hyz]
              _ = z := by abel
          rw [this]; exact hz'))
  have JY : ∀ κ ∈ KY, ψ (q - κ) - ((t : ℝ) : 𝕋) ∈ Jset (1 - 2 * t) := fun κ hκ =>
    conv κ (lift_J hψs hv₀ htpos ht sX sZ (hz hKYG κ hκ)
      (by rintro ⟨x, hx, z, hz', hxz⟩
          apply D.TYX κ hκ x (gint_subset hx)
          have : q - (κ + x) = z := by
            calc q - (κ + x) = (q - κ) - x := by abel
              _ = (x + z) - x := by rw [← show x + z = q - κ from hxz]
              _ = z := by abel
          rw [this]; exact hz'))
  have JZ : ∀ κ ∈ KZ, ψ (q - κ) - ((t : ℝ) : 𝕋) ∈ Jset (1 - 2 * t) := fun κ hκ =>
    conv κ (lift_J hψs hv₀ htpos ht sX sY (hz hKZG κ hκ)
      (by rintro ⟨x, hx, y, hy, hxy⟩
          apply D.TZY κ hκ y (gint_subset hy)
          have : q - (κ + y) = x := by
            calc q - (κ + y) = (q - κ) - y := by abel
              _ = (x + y) - y := by rw [← show x + y = q - κ from hxy]
              _ = x := by abel
          rw [this]; exact hx))
  refine D.to_master hL ψ (psi_nontrivial hψ2 hsurj) (a := 1 - 2 * t) (by linarith) (by linarith)
    _ _ _ JX JY JZ ?_ ?_
  · rw [hψ2 q D.qG, chi_eq_theta χ q, ← htdef, ← AddCircle.coe_add, ← AddCircle.coe_add,
      ← AddCircle.coe_add, show t + t + t + (1 + (1 - 2 * t)) = t + 2 by ring, AddCircle.coe_add,
      coe_two, add_zero]
  · obtain ⟨κ, hκ, he⟩ := hrem
    rcases hκ with hκ | hκ | hκ
    · exact ⟨κ, Or.inl ⟨hκ, he⟩⟩
    · exact ⟨κ, Or.inr (Or.inl ⟨hκ, he⟩)⟩
    · exact ⟨κ, Or.inr (Or.inr ⟨hκ, he⟩)⟩

end BridgePlan.Windows
