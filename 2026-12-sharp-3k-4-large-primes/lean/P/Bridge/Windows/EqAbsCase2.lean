import P.Bridge.Windows.EqAbsZero

/-!
# Lemma equalspans, analytic part: Case 2

`case2`: there is no `z ∈ [0,2]` with `gam ≤ 0` on `[0,z]`, `gam ≥ 0` on `[z,2]`, no hole of `r₁ dx`
in `(0,z)` (`Sbar` flat on `[2, 2+z]`) and no hole of `ℓ dx` in `(z,2)` (`Sbar` flat on `[z,2]`).
Then `s = f` on `(0,z)`; the exterior point `4 - t` of Gaps, with `f = 0` on `(t, d)`, `d = t + 2ε`,
gives `gam(m + d) ≤ gam(d) + gam(m) < 0` by (D1) (`case2_left`, `d < z`); `t ≤ z ≤ d` contradicts the
signs; `t > z` is the reflected case (w5, Case 2).
-/

open Set

namespace BridgePlan.Above

namespace EqAbs

namespace Setup

variable {C : Cfg} (h : Setup C)
include h

/-- Case 2, the gap to the left of `z`. -/
theorem case2_left {z : ℝ} (hz2 : z ≤ 2)
    (gL : ∀ x, 0 ≤ x → x ≤ z → gam C x ≤ 0) (gR : ∀ x, z ≤ x → x ≤ 2 → 0 ≤ gam C x)
    (pV : Sbar C (2 + z) = Sbar C 2)
    {t : ℝ} (ht0 : 0 ≤ t) (hdz : t + (C.L - 4) < z) (hflat : F C (t + (C.L - 4)) = F C t)
    (hx : 4 - t ∈ C.As ∨ 4 - t ∈ C.Bs) : False := by
  have hL := C.hL
  obtain ⟨d, hd⟩ : ∃ d, d = t + (C.L - 4) := ⟨_, rfl⟩
  rw [← hd] at hdz hflat
  -- `s = f` on `[0,z]`
  have sF : ∀ x y, 0 ≤ x → x ≤ y → y ≤ z → C.S y - C.S x = F C y - F C x := by
    intro x y hx hxy hy
    have i := h.ident hx hxy (by linarith)
    have m1 := Sbar_mono C (show 2 ≤ x + 2 by linarith)
    have m2 := Sbar_mono C (show x + 2 ≤ y + 2 by linarith)
    have m3 := Sbar_mono C (show y + 2 ≤ 2 + z by linarith)
    have e : Sbar C y - Sbar C x = (y - x) - (C.S y - C.S x) := by unfold Sbar; ring
    linarith
  have hm0 : 0 ≤ min z (2 - d) := le_min (by linarith) (by linarith)
  have hmz : min z (2 - d) ≤ z := min_le_left _ _
  have hmd : min z (2 - d) ≤ 2 - d := min_le_right _ _
  obtain ⟨m, hm⟩ : ∃ m, m = min z (2 - d) := ⟨_, rfl⟩
  rw [← hm] at hm0 hmz hmd
  have dom := h.domF hx (u := C.L) (v := C.L + m) (by linarith) (by linarith)
    (by linarith)
  rw [show C.L - (4 - t) = d by rw [hd]; ring, show C.L + m - (4 - t) = m + d by rw [hd]; ring] at dom
  have p1 : C.S C.L = C.S 0 + 3 := by have := C.perS 0; rwa [zero_add] at this
  have p2 : C.S (C.L + m) = C.S m + 3 := by rw [add_comm]; exact C.perS m
  have sm := sF 0 m le_rfl hm0 hmz
  rw [F_zero] at sm
  have hgd : gam C d = gam C t - (C.L - 4) := by unfold gam; rw [hflat, hd]; ring
  have gt := gL t ht0 (by rw [hd] at hdz; linarith)
  have gm := gL m hm0 hmz
  have key : gam C (m + d) ≤ gam C d + gam C m := by unfold gam; linarith
  rcases le_total z (2 - d) with h1 | h1
  · have hmz' : m = z := by rw [hm]; exact min_eq_left h1
    have := gR (m + d) (by rw [hmz']; linarith [hd]) (by linarith)
    linarith
  · have hm' : m = 2 - d := by rw [hm]; exact min_eq_right h1
    subst hm'
    rw [show 2 - d + d = 2 by ring, h.gam_two] at key
    linarith

/-- **Case 2.** -/
theorem case2 {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z ≤ 2)
    (gL : ∀ x, 0 ≤ x → x ≤ z → gam C x ≤ 0) (gR : ∀ x, z ≤ x → x ≤ 2 → 0 ≤ gam C x)
    (pV : Sbar C (2 + z) = Sbar C 2) (pU : Sbar C z = Sbar C 2) : False := by
  obtain ⟨t, ht0, ht2, hflat, hx⟩ := h.gapF
  have hL := C.hL
  rcases lt_or_ge (t + (C.L - 4)) z with h1 | h1
  · exact h.case2_left hz2 gL gR pV ht0 h1 hflat hx
  rcases le_or_gt t z with h2 | h2
  · have a1 := gL t ht0 h2
    have a2 := gR (t + (C.L - 4)) h1 ht2
    have : gam C (t + (C.L - 4)) = gam C t - (C.L - 4) := by unfold gam; rw [hflat]; ring
    linarith
  · -- the reflected case
    have hr := h.refl
    have eL : (C.refl 2 2).L = C.L := rfl
    have gL' : ∀ x, 0 ≤ x → x ≤ 2 - z → gam (C.refl 2 2) x ≤ 0 := by
      intro x hx0 hx1
      rw [h.gam_refl]; have := gR (2 - x) (by linarith) (by linarith); linarith
    have gR' : ∀ x, 2 - z ≤ x → x ≤ 2 → 0 ≤ gam (C.refl 2 2) x := by
      intro x hx0 hx1
      rw [h.gam_refl]; have := gL (2 - x) (by linarith) (by linarith); linarith
    have pV' : Sbar (C.refl 2 2) (2 + (2 - z)) = Sbar (C.refl 2 2) 2 := by
      rw [Sbar_refl, Sbar_refl, show 4 - (2 + (2 - z)) = z by ring, show (4 : ℝ) - 2 = 2 by norm_num,
        pU]
    have hflat' : F (C.refl 2 2) (2 - (t + (C.L - 4)) + ((C.refl 2 2).L - 4)) =
        F (C.refl 2 2) (2 - (t + (C.L - 4))) := by
      rw [h.F_refl, h.F_refl, eL, show 2 - (2 - (t + (C.L - 4)) + (C.L - 4)) = t by ring,
        show 2 - (2 - (t + (C.L - 4))) = t + (C.L - 4) by ring, hflat]
    have hx' : 4 - (2 - (t + (C.L - 4))) ∈ (C.refl 2 2).As ∨
        4 - (2 - (t + (C.L - 4))) ∈ (C.refl 2 2).Bs := by
      rw [As_refl, Bs_refl, show 2 - (4 - (2 - (t + (C.L - 4)))) = 4 - t + ((-1 : ℤ) : ℝ) * C.L by
        push_cast; ring]
      rcases hx with hx | hx
      · exact Or.inl (C.perAs _ _ hx)
      · exact Or.inr (C.perBs _ _ hx)
    exact hr.case2_left (z := 2 - z) (t := 2 - (t + (C.L - 4))) (by linarith) gL' gR' pV'
      (by linarith) (by rw [eL]; linarith) hflat' hx'

end Setup

end EqAbs

end BridgePlan.Above
