import P.Bridge.Windows.EqAbsCase2
import P.Bridge.Windows.EqAbsShape

/-!
# Lemma equalspans, analytic part: assembly (`equalAbsStmt : EqualAbsStmt`)

`Setup.main` (w5 Lemma equalspans, from "Zero sets" on): `gam = 0` on `[0, u0]` and `[w0, 2]`, so the
gap gives `u0 < w0`. If `gam ≤ 0` on `[u0, w0]`, Case 2 at `w0`. Otherwise let `z₁` be the first point
of `[u0, w0]` where `gam > 0` starts; `gam(z₁) = 0`, `gam ≤ 0` on `[0, z₁]`. If `gam ≥ 0` on `[z₁, 2]`,
Case 2 at `z₁`; otherwise a positive component `(x, z)` of `gam` ends at `z < w0`: Case 1. For Case 2,
`r₁ = 0` on `(0, z)` and `ℓ = 0` on `(z, 2)` because the holes there are zero holes, isolated
(`z ≤ w0`, `u0 ≤ z`).
-/

open Set

namespace BridgePlan.Above

namespace EqAbs

lemma gam_cont (C : Cfg) : Continuous (gam C) :=
  (continuous_const.mul (F_cont C)).sub continuous_id

namespace Setup

variable {C : Cfg} (h : Setup C)
include h

/-- Case 2 at a sign change `z ∈ [u0, w0]`. -/
theorem case2_of {z : ℝ} (hz1 : u0 C ≤ z) (hz2 : z ≤ w0 C)
    (gL : ∀ x, 0 ≤ x → x ≤ z → gam C x ≤ 0) (gR : ∀ x, z ≤ x → x ≤ 2 → 0 ≤ gam C x) : False := by
  have u0n := u0_nonneg C
  have w02 := w0_le_two C
  apply h.case2 (z := z) (by linarith) (by linarith) gL gR
  · -- no hole of `r₁ dx` in `(0, z)`
    have key : ∀ z', 0 ≤ z' → z' < z → Sbar C 2 = Sbar C (2 + z') := by
      intro z' hz'0 hz'
      apply const_of_isolated (Sbar_mono C) (Sbar_cont C) (by linarith)
      intro x hx
      obtain ⟨δ, hδ, hiso⟩ := isolated_of_not_acc (not_accV (C := C) (x := x - 2)
        (by linarith [hx.2]))
      refine ⟨δ, hδ, fun y hy hyx hs => ?_⟩
      have hs' : InSupp (Sbar C) (2 + (y - 2)) := by rwa [show 2 + (y - 2) = y by ring]
      have g1 := h.signV hs' (by linarith [hy.1]) (by linarith [hy.2])
      have g2 := gL (y - 2) (by linarith [hy.1]) (by linarith [hy.2])
      have := hiso (y - 2) ⟨hs', by linarith [hy.1], by linarith [hy.2], by linarith⟩
        (by rw [show y - 2 - (x - 2) = y - x by ring]; exact hyx)
      linarith
    rcases (show 0 ≤ z by linarith).lt_or_eq with hz0 | hz0
    · apply le_antisymm ?_ (Sbar_mono C (by linarith))
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨z', h1, h2, h3⟩ : ∃ z', 0 ≤ z' ∧ z' < z ∧ z - z' ≤ ε :=
        ⟨max 0 (z - ε), le_max_left _ _, max_lt hz0 (by linarith),
          by have := le_max_right 0 (z - ε); linarith⟩
      have := key z' h1 h2
      have := Sbar_lip C (show 2 + z' ≤ 2 + z by linarith)
      linarith
    · rw [← hz0, add_zero]
  · -- no hole of `ℓ dx` in `(z, 2)`
    have key : ∀ z'', z < z'' → z'' ≤ 2 → Sbar C z'' = Sbar C 2 := by
      intro z'' hz1' hz2'
      apply const_of_isolated (Sbar_mono C) (Sbar_cont C) hz2'
      intro x hx
      obtain ⟨δ, hδ, hiso⟩ := isolated_of_not_acc (not_accU (C := C) (x := x) (by linarith [hx.1]))
      refine ⟨δ, hδ, fun y hy hyx hs => ?_⟩
      have g1 := h.signU hs (by linarith [hy.1]) (by linarith [hy.2])
      have g2 := gR y (by linarith [hy.1]) (by linarith [hy.2])
      exact hiso y ⟨hs, by linarith [hy.1], by linarith [hy.2], by linarith⟩ hyx
    rcases (show z ≤ 2 by linarith).lt_or_eq with hz2' | hz2'
    · apply le_antisymm (Sbar_mono C (by linarith)) ?_
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨z'', h1, h2, h3⟩ : ∃ z'', z < z'' ∧ z'' ≤ 2 ∧ z'' - z ≤ ε :=
        ⟨min 2 (z + ε), lt_min hz2' (by linarith), min_le_left _ _,
          by have := min_le_right 2 (z + ε); linarith⟩
      have := key z'' h1 h2
      have := Sbar_lip C h1.le
      linarith
    · rw [hz2']

/-- **w5 Lemma equalspans, analytic part.** -/
theorem main : False := by
  have hL := C.hL
  obtain ⟨t, ht0, ht2, hflat, -⟩ := h.gapF
  have hgt : gam C (t + (C.L - 4)) = gam C t - (C.L - 4) := by unfold gam; rw [hflat]; ring
  have u0n := u0_nonneg C
  have u02 := u0_le_two C
  have w0n := w0_nonneg C
  have w02 := w0_le_two C
  -- `u0 < w0`
  have huw : u0 C < w0 C := by
    by_contra hle; push Not at hle
    have e : ∀ y, 0 ≤ y → y ≤ 2 → gam C y = 0 := fun y h0 h2 => by
      rcases le_total y (u0 C) with h1 | h1
      · exact h.zero_upto_u0 h0 h1
      · exact h.zero_from_w0 (by linarith) h2
    have := e t ht0 (by linarith)
    have := e (t + (C.L - 4)) (by linarith) ht2
    linarith
  by_cases hP : ∃ x, u0 C ≤ x ∧ x ≤ w0 C ∧ 0 < gam C x
  swap
  · push Not at hP
    apply h.case2_of (z := w0 C) huw.le le_rfl
    · intro x hx0 hx
      rcases le_total x (u0 C) with h1 | h1
      · rw [h.zero_upto_u0 hx0 h1]
      · exact hP x h1 hx
    · intro x hx hx2; rw [h.zero_from_w0 hx hx2]
  -- the first point `z₁` of `[u0, w0]` where `gam` becomes positive
  have hPne : {x | u0 C ≤ x ∧ x ≤ w0 C ∧ 0 < gam C x}.Nonempty := hP
  have hPb : BddBelow {x | u0 C ≤ x ∧ x ≤ w0 C ∧ 0 < gam C x} := ⟨u0 C, fun x hx => hx.1⟩
  obtain ⟨z1, hz1⟩ : ∃ z1, z1 = sInf {x | u0 C ≤ x ∧ x ≤ w0 C ∧ 0 < gam C x} := ⟨_, rfl⟩
  have z1u : u0 C ≤ z1 := by rw [hz1]; exact le_csInf hPne (fun x hx => hx.1)
  have z1w : z1 ≤ w0 C := by
    obtain ⟨x, hx⟩ := hPne; rw [hz1]; exact (csInf_le hPb hx).trans hx.2.1
  have notP : ∀ x, x < z1 → ¬ (u0 C ≤ x ∧ x ≤ w0 C ∧ 0 < gam C x) := fun x hx hxP => by
    rw [hz1] at hx; exact absurd (csInf_le hPb hxP) (not_le.2 hx)
  have gz1le : gam C z1 ≤ 0 := by
    rcases z1u.lt_or_eq with hlt | heq
    · by_contra hpos; push Not at hpos
      obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x, u0 C < x ∧ x < z1 ∧ z1 - x < gam C z1 :=
        ⟨max (u0 C + (z1 - u0 C) / 2) (z1 - gam C z1 / 2), lt_max_of_lt_left (by linarith),
          max_lt (by linarith) (by linarith),
          by have := le_max_right (u0 C + (z1 - u0 C) / 2) (z1 - gam C z1 / 2); linarith⟩
      have a := abs_le.1 (h.gam_abs hx2.le)
      exact notP x hx2 ⟨hx1.le, by linarith, by linarith [a.1, a.2]⟩
    · rw [← heq, h.zero_upto_u0 u0n le_rfl]
  have gz1ge : 0 ≤ gam C z1 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨x, hxP, hx⟩ := exists_lt_of_csInf_lt hPne
      (show sInf {x | u0 C ≤ x ∧ x ≤ w0 C ∧ 0 < gam C x} < z1 + ε by rw [← hz1]; linarith)
    have hxz : z1 ≤ x := by rw [hz1]; exact csInf_le hPb hxP
    have a := abs_le.1 (h.gam_abs hxz)
    linarith [hxP.2.2, a.1, a.2]
  have gz1 : gam C z1 = 0 := le_antisymm gz1le gz1ge
  have gL1 : ∀ x, 0 ≤ x → x ≤ z1 → gam C x ≤ 0 := by
    intro x hx0 hx
    rcases le_total x (u0 C) with h1 | h1
    · rw [h.zero_upto_u0 hx0 h1]
    rcases hx.lt_or_eq with h2 | h2
    · by_contra hpos; push Not at hpos
      exact notP x h2 ⟨h1, by linarith, hpos⟩
    · rw [h2]; exact gz1le
  by_cases hR : ∀ x, z1 ≤ x → x ≤ 2 → 0 ≤ gam C x
  · exact h.case2_of z1u z1w gL1 hR
  push Not at hR
  obtain ⟨y, hy1, hy2, hy3⟩ := hR
  have hyw : y < w0 C := by
    by_contra hle; push Not at hle
    rw [h.zero_from_w0 hle hy2] at hy3; exact lt_irrefl _ hy3
  have hzy : z1 < y := by
    rcases hy1.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, gz1] at hy3; exact absurd hy3 (lt_irrefl 0)
  obtain ⟨x, hxP, hxy⟩ := exists_lt_of_csInf_lt hPne
    (show sInf {x | u0 C ≤ x ∧ x ≤ w0 C ∧ 0 < gam C x} < y by rw [← hz1]; exact hzy)
  have hxz1 : z1 ≤ x := by rw [hz1]; exact csInf_le hPb hxP
  have gx := hxP.2.2
  -- the first zero `z` of `gam` after `x`
  have hQc : IsCompact (Icc x y ∩ {w | gam C w ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le (gam_cont C) continuous_const)
  have hQne : (Icc x y ∩ {w | gam C w ≤ 0}).Nonempty := ⟨y, ⟨hxy.le, le_rfl⟩, hy3.le⟩
  have hz := hQc.sInf_mem hQne
  obtain ⟨z, hzdef⟩ : ∃ z, z = sInf (Icc x y ∩ {w | gam C w ≤ 0}) := ⟨_, rfl⟩
  rw [← hzdef] at hz
  have hQlb : ∀ w ∈ Icc x y ∩ {w | gam C w ≤ 0}, z ≤ w := fun w hw => by
    rw [hzdef]; exact csInf_le hQc.bddBelow hw
  have hxz : x < z := by
    rcases hz.1.1.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hz; exact absurd hz.2 (not_le.2 gx)
  have pos : ∀ w, x < w → w < z → 0 < gam C w := by
    intro w h1 h2
    by_contra hle; push Not at hle
    exact absurd (hQlb w ⟨⟨h1.le, by linarith [hz.1.2]⟩, hle⟩) (not_le.2 h2)
  have gz : gam C z = 0 := by
    apply le_antisymm hz.2
    by_contra hneg; push Not at hneg
    obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w, x < w ∧ w < z ∧ z - w < -gam C z :=
      ⟨max ((x + z) / 2) (z + gam C z / 2), lt_max_of_lt_left (by linarith),
        max_lt (by linarith) (by linarith),
        by have := le_max_right ((x + z) / 2) (z + gam C z / 2); linarith⟩
    have a := abs_le.1 (h.gam_abs hw2.le)
    have := pos w hw1 hw2
    linarith [a.1, a.2]
  have hc := h.case1_of (y0 := x) (z := z) (by linarith) hxz (by linarith [hz.1.2]) gz pos
  exact Case1.of_gap h hc

end Setup

end EqAbs

/-- **w5 Lemma equalspans, analytic part** (`EqualAbsStmt`), proved. -/
theorem equalAbsStmt : EqualAbsStmt := by
  intro C hs hE pA pB
  exact EqAbs.Setup.main ⟨hs, hE, pA, pB⟩

end BridgePlan.Above
