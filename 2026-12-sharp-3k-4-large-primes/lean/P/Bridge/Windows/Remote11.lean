import P.Bridge.Windows.Remote10

/-!
# Remote points, case B2: `RemoteStmtB2` proved (no grid needed)

Exterior case with all sides `ψ`-bands `ψ⁻¹(a_P + (0, s/2)) ∪ ψ⁻¹(a_P + 1/2 + (s/2, 1/4))`,
`t = θ q = 1/2 + s`. Here the configuration is already impossible in the limit: put
`c = ψ q - (a_X + a_Y + a_Z)`; then `2c = χ q = 1/2 + s`, so `c ∈ {1/4 + s/2, 3/4 + s/2}`. A point `x` of
the lower band of `X` with `θ x = s/2` has `ψ(q - x) - (a_Y + a_Z) = c - s/4`, whose lift is
`1/4 + s/4` or `3/4 + s/4`; neither lies in `{0, s} ∪ [1/2, 1/2 + s/2] ∪ [3/4 + s/2, 1)` (`s ≠ 1/3`),
contrary to `lift_J2` (the avoidance of `q - x` by the open sum of `Y` and `Z`).

(w5 treats this shape together with the others in "the common shape"; the forced value of `q` there,
`2 + 2a` in w5's units, is incompatible with `2ψ = π` in the exterior case, so w5's remote analysis
is not needed for it.)
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq}

/-- **The remote statement of case B2.** -/
theorem remoteStmtB2 : RemoteStmtB2 F := by
  intro hG hα χ X Y Z KX KY KZ uX uY uZ q D hL ht hs ψ hψ2 aX aY aZ hX2 hY2 hZ2 hbX hbY hbZ _
  set s := theta χ q - 1 / 2 with hsdef
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 / 2 := by have := theta_lt_one χ q; linarith
  have hs3 : s ≠ 1 / 3 := by rcases hs with h | h <;> intro e <;> linarith
  have hsurj := D.surj
  have hψs := psi_surj hψ2 hsurj
  set h : 𝕋 := ((1 / 2 : ℝ) : 𝕋) with hh
  have hvh : ∀ {v : 𝕋}, 2 • v = 0 → 2 • (v + h) = 0 := by
    intro v hv
    rw [smul_add, hv, zero_add, hh, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, AddCircle.coe_period]
  have hsub : ∀ {P : Set Amb} {v : 𝕋}, 2 • v = 0 → LB (hG := hG) (χ := χ) P ψ v s →
      UB (hG := hG) (χ := χ) P ψ (v + h) s → (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcs2 v s ⊆ P := by
    intro P v hv hLP hUP x ⟨hx, hx'⟩
    rcases hx' with h1 | h2
    · exact LB_sub hψ2 hv hs1.le hLP ⟨hx, h1⟩
    · exact UB_sub hψ2 (hvh hv) hs0.le hUP ⟨hx, h2⟩
  have sY := hsub hY2 hbY.1 hbY.2
  have sZ := hsub hZ2 hbZ.1 hbZ.2
  -- a point of the lower band of `X` with `θ x = s/2`
  obtain ⟨x, hxG, hψx⟩ := hψs (((s / 4 : ℝ) : 𝕋) + aX)
  have hχx : χ x = ((s / 2 : ℝ) : 𝕋) := by
    rw [← hψ2 x hxG, hψx, smul_add, hX2, add_zero, ← AddCircle.coe_nsmul]
    congr 1; push_cast; ring
  have hθx : theta χ x = s / 2 := theta_eq_of_chi χ (by linarith) (by linarith) hχx
  have hxX : x ∈ X := by
    refine (hbX.1 x hxG (by rw [hθx]; exact ⟨by linarith, by linarith⟩)).2 ?_
    rw [hψx, hθx]; congr 2; ring
  have hκ : x ∈ KX := D.XK hxX
  -- the value of `ψ (q - x)`
  have hJ := lift_J2 hψs hY2 hZ2 hs0 hs1 sY sZ (hG.L.G.sub_mem D.qG hxG)
    (by rintro ⟨y, hy, z, hz', hyz⟩
        apply D.TXY x hκ y (gint_subset hy)
        have : q - (x + y) = z := by
          calc q - (x + y) = (q - x) - y := by abel
            _ = (y + z) - y := by rw [← show y + z = q - x from hyz]
            _ = z := by abel
        rw [this]; exact hz')
  set c : 𝕋 := ψ q - (aX + aY + aZ) with hc
  have h2c : 2 • (c - ((1 / 4 + s / 2 : ℝ) : 𝕋)) = 0 := by
    rw [smul_sub, hc, smul_sub, hψ2 q D.qG, chi_eq_theta χ q, smul_add, smul_add, hX2, hY2, hZ2,
      add_zero, add_zero, sub_zero, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub]
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨0, by rw [hsdef]; push_cast; ring⟩
  have hval : ψ (q - x) - (aY + aZ) = c - ((s / 4 : ℝ) : 𝕋) := by
    rw [map_sub, hψx, hc]; abel
  rw [hval] at hJ
  rcases two_torsion' h2c with e | e
  · rw [sub_eq_zero] at e
    rw [e, ← AddCircle.coe_sub, lift_coe (by linarith) (by linarith)] at hJ
    rcases hJ with h1 | h1 | h1 | h1
    · linarith
    · exact hs3 (by linarith)
    · linarith [h1.1]
    · linarith
  · rw [sub_eq_iff_eq_add] at e
    rw [e, ← AddCircle.coe_add, ← AddCircle.coe_sub, lift_coe (by linarith) (by linarith)] at hJ
    rcases hJ with h1 | h1 | h1 | h1
    · linarith
    · linarith
    · linarith [h1.2]
    · linarith

end BridgePlan.Windows
