import P.Bridge.Windows.EqAbsZero

/-!
# Lemma equalspans, analytic part: Case 1, the data at the end of a positive component

`Case1 C z`: `0 < z < 2`, `gam(z) = 0`, `z` is a hole of `ℓ dx` approached by such holes from the
right and of `r₁ dx` approached from the left, `f` nonincreasing on `(0,z)` (`monoL`) and nondecreasing
on `(z,2)` (`monoR`), as increments under shifts. Preserved by the reflection (`Case1.refl`).

`Setup.case1_of` (w5, Case 1, first half): if `(y0, z)` is a component of `{gam > 0}` with `z < w0`,
these data hold: `ℓ = 0` on `(y0,z)`, so `r₁` has mass at the left of `z`; comparing (D2) at those
holes with equality at `z` gives `monoR`, hence `gam ≤ 0` on `[z,2]` (chord inequality); as `z` is not an
accumulation point of zero `V`-holes, `r₁ = 0` just after `z`, so `ℓ` has mass at the right of `z`,
which gives `monoL`.
-/

open Set

namespace BridgePlan.Above

namespace EqAbs

/-- The data of Case 1 at `z`. -/
structure Case1 (C : Cfg) (z : ℝ) : Prop where
  z0 : 0 < z
  z2 : z < 2
  gz : gam C z = 0
  sU : InSupp (Sbar C) z
  sV : InSupp (Sbar C) (2 + z)
  accU : ∀ δ > 0, ∃ u ∈ Ioo z (z + δ), InSupp (Sbar C) u
  accV : ∀ δ > 0, ∃ v ∈ Ioo (z - δ) z, InSupp (Sbar C) (2 + v)
  monoL : ∀ t, 0 ≤ t → ∀ x y, 0 ≤ x → x ≤ y → y + t ≤ z →
    F C (y + t) - F C (x + t) ≤ F C y - F C x
  monoR : ∀ t, 0 ≤ t → ∀ x y, z ≤ x → x ≤ y → y + t ≤ 2 →
    F C y - F C x ≤ F C (y + t) - F C (x + t)

/-- The data of Case 1 pass to the reflected configuration. -/
theorem Case1.refl {C : Cfg} {z : ℝ} (h : Setup C) (hc : Case1 C z) :
    Case1 (C.refl 2 2) (2 - z) where
  z0 := by linarith [hc.z2]
  z2 := by linarith [hc.z0]
  gz := by rw [h.gam_refl, show 2 - (2 - z) = z by ring, hc.gz, neg_zero]
  sU := (inSupp_refl C _).2 (by rw [show 4 - (2 - z) = 2 + z by ring]; exact hc.sV)
  sV := (inSupp_refl C _).2 (by rw [show 4 - (2 + (2 - z)) = z by ring]; exact hc.sU)
  accU := fun δ hδ => by
    obtain ⟨v, hv, hs⟩ := hc.accV δ hδ
    exact ⟨2 - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      (inSupp_refl C _).2 (by rw [show 4 - (2 - v) = 2 + v by ring]; exact hs)⟩
  accV := fun δ hδ => by
    obtain ⟨u, hu, hs⟩ := hc.accU δ hδ
    exact ⟨2 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      (inSupp_refl C _).2 (by rw [show 4 - (2 + (2 - u)) = u by ring]; exact hs)⟩
  monoL := fun t ht x y hx hxy hy => by
    simp only [h.F_refl]
    have := hc.monoR t ht (2 - y - t) (2 - x - t) (by linarith) (by linarith) (by linarith)
    rw [show 2 - x - t + t = 2 - x by ring, show 2 - y - t + t = 2 - y by ring] at this
    rw [show 2 - (y + t) = 2 - y - t by ring, show 2 - (x + t) = 2 - x - t by ring]
    linarith
  monoR := fun t ht x y hx hxy hy => by
    simp only [h.F_refl]
    have := hc.monoL t ht (2 - y - t) (2 - x - t) (by linarith) (by linarith) (by linarith)
    rw [show 2 - x - t + t = 2 - x by ring, show 2 - y - t + t = 2 - y by ring] at this
    rw [show 2 - (y + t) = 2 - y - t by ring, show 2 - (x + t) = 2 - x - t by ring]
    linarith

/-- Chord inequality for `F` where `f` is nondecreasing (`gam` convex). -/
lemma chordR {C : Cfg} {z : ℝ} (hz : z ≤ 2)
    (monoR : ∀ t, 0 ≤ t → ∀ x y, z ≤ x → x ≤ y → y + t ≤ 2 →
      F C y - F C x ≤ F C (y + t) - F C (x + t))
    {x y w : ℝ} (hx : z ≤ x) (hxy : x ≤ y) (hyw : y ≤ w) (hw : w ≤ 2) :
    (F C y - F C x) * (w - y) ≤ (y - x) * (F C w - F C y) := by
  have H : Windows.Profile.Hyp (fun s t => F C (z + t) - F C (z + s)) (2 - z) :=
    { add := fun a b c _ _ _ _ => by ring
      nn := fun a b _ hab _ => by
        have := F_mono C (show z + a ≤ z + b by linarith); show 0 ≤ F C (z + b) - F C (z + a)
        linarith
      len := fun a b _ hab _ => by
        have := F_lip C (show z + a ≤ z + b by linarith); show F C (z + b) - F C (z + a) ≤ b - a
        linarith
      mono := fun a b hh ha hab hh0 hbh => by
        have := monoR (b - a) (by linarith) (z + a) (z + a + hh) (by linarith) (by linarith)
          (by linarith)
        rw [show z + a + hh + (b - a) = z + (b + hh) by ring, show z + a + (b - a) = z + b by ring,
          show z + a + hh = z + (a + hh) by ring] at this
        show F C (z + (a + hh)) - F C (z + a) ≤ F C (z + (b + hh)) - F C (z + b)
        linarith }
  have c := H.chord (a := x - z) (b := y - z) (c := w - z) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have e1 : z + (x - z) = x := by ring
  have e2 : z + (y - z) = y := by ring
  have e3 : z + (w - z) = w := by ring
  simp only [e1, e2, e3] at c
  rw [show w - z - (y - z) = w - y by ring, show y - z - (x - z) = y - x by ring] at c
  exact c

namespace Setup

variable {C : Cfg} (h : Setup C)
include h

/-- **Case 1, the data at the end `z` of a positive component `(y0, z)` of `gam`.** -/
theorem case1_of {y0 z : ℝ} (hy0 : 0 ≤ y0) (hyz : y0 < z) (hzw : z < w0 C) (hgz : gam C z = 0)
    (hpos : ∀ x, y0 < x → x < z → 0 < gam C x) : Case1 C z := by
  have hz2 : z < 2 := lt_of_lt_of_le hzw (w0_le_two C)
  have hz0 : 0 < z := by linarith
  -- no `U`-hole in `(y0, z)`
  have flatU : ∀ x y, y0 ≤ x → x ≤ y → y ≤ z → Sbar C x = Sbar C y := by
    intro x y hx hxy hy
    apply eq_of_no_supp (Sbar_mono C) (Sbar_cont C) hxy
    intro w hw hs
    have := h.signU hs (by linarith [hw.1]) (by linarith [hw.2])
    have := hpos w (by linarith [hw.1]) (by linarith [hw.2])
    linarith
  -- `V`-holes accumulate at `z` from the left
  have accV : ∀ δ > 0, ∃ v ∈ Ioo (z - δ) z, InSupp (Sbar C) (2 + v) := by
    intro δ hδ
    have hm : 0 < min δ (z - y0) := lt_min hδ (by linarith)
    obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = min δ (z - y0) / 2 := ⟨_, rfl⟩
    have h1 : δ' < z - y0 := by have := min_le_right δ (z - y0); linarith
    have h2 : δ' < δ := by have := min_le_left δ (z - y0); linarith
    have h3 : 0 < δ' := by linarith
    have i := h.ident (show 0 ≤ z - δ' by linarith) (show z - δ' ≤ z by linarith) hz2.le
    have fl := flatU (z - δ') z (by linarith) (by linarith) le_rfl
    have g := hpos (z - δ') (by linarith) (by linarith)
    have hF : F C z - F C (z - δ') < δ' := by unfold gam at g hgz; linarith
    obtain ⟨w, hw, hs⟩ := exists_supp_of_lt (Sbar_mono C) (Sbar_cont C)
      (show z - δ' + 2 ≤ z + 2 by linarith) (by linarith)
    exact ⟨w - 2, ⟨by linarith [hw.1], by linarith [hw.2]⟩, by rwa [show 2 + (w - 2) = w by ring]⟩
  have sV : InSupp (Sbar C) (2 + z) := inSupp_of_near (Sbar_mono C) fun δ hδ => by
    obtain ⟨v, hv, hs⟩ := accV δ hδ
    exact ⟨2 + v, by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2], hs⟩
  have eqVz : ∀ x y, z ≤ x → x ≤ y → y ≤ 2 →
      (F C y - F C x) + (F C (2 + z - x) - F C (2 + z - y)) = y - x :=
    fun x y hx hxy hy => h.eqV sV hz0.le hz2.le hgz hx hxy hy
  -- `f` nondecreasing on `(z, 2)`
  have monoR : ∀ t, 0 ≤ t → ∀ x y, z ≤ x → x ≤ y → y + t ≤ 2 →
      F C y - F C x ≤ F C (y + t) - F C (x + t) := by
    have G := shift_anti_of_small (Ψ := fun x => x - F C (z + x))
      (fun a b hab => by
        have := F_lip C (show z + a ≤ z + b by linarith)
        show a - F C (z + a) ≤ b - F C (z + b); linarith)
      (fun a b hab => by
        have := F_mono C (show z + a ≤ z + b by linarith)
        show b - F C (z + b) - (a - F C (z + a)) ≤ b - a; linarith)
      (u := 2 - z) (fun ε hε => by
        obtain ⟨v, hv, hs⟩ := accV (min ε z) (lt_min hε hz0)
        have hv1 := hv.1; have hv2 := hv.2
        have hmin1 := min_le_left ε z; have hmin2 := min_le_right ε z
        refine ⟨z - v, ⟨by linarith, by linarith⟩, fun x y hx hxy hy => ?_⟩
        have i1 := h.holeV hs (by linarith) (x := 2 - y - (z - v)) (y := 2 - x - (z - v))
          (by linarith) (by linarith) (by linarith)
        have i2 := eqVz (2 - y - (z - v)) (2 - x - (z - v)) (by linarith) (by linarith)
          (by linarith)
        rw [show 2 + v - (2 - y - (z - v)) = z + y by ring,
          show 2 + v - (2 - x - (z - v)) = z + x by ring] at i1
        rw [show 2 + z - (2 - y - (z - v)) = z + (y + (z - v)) by ring,
          show 2 + z - (2 - x - (z - v)) = z + (x + (z - v)) by ring] at i2
        show y + (z - v) - F C (z + (y + (z - v))) - (x + (z - v) - F C (z + (x + (z - v)))) ≤
          y - F C (z + y) - (x - F C (z + x))
        linarith)
    intro t ht x y hx hxy hy
    have := G t ht (x - z) (y - z) (by linarith) (by linarith) (by linarith)
    have e : (y - z + t - F C (z + (y - z + t))) - (x - z + t - F C (z + (x - z + t))) ≤
        (y - z - F C (z + (y - z))) - (x - z - F C (z + (x - z))) := this
    rw [show z + (y - z + t) = y + t by ring, show z + (x - z + t) = x + t by ring,
      show z + (y - z) = y by ring, show z + (x - z) = x by ring] at e
    linarith
  -- `gam ≤ 0` on `[z, 2]`
  have F2 := h.F_two
  have Fz : F C z = z / 2 := by unfold gam at hgz; linarith
  have gR : ∀ x, z ≤ x → x ≤ 2 → gam C x ≤ 0 := by
    intro x hx hx2
    have c := chordR hz2.le monoR (le_refl z) hx hx2 le_rfl
    rw [Fz, F2] at c
    by_contra hcon; push Not at hcon
    have h1 : 0 < (2 - z) * gam C x := mul_pos (by linarith) hcon
    unfold gam at h1
    nlinarith
  -- no `V`-hole just after `z`
  obtain ⟨δ1, hδ1, hiso⟩ := isolated_of_not_acc (not_accV hzw)
  have noV : ∀ v, z < v → v < z + min δ1 (2 - z) → ¬ InSupp (Sbar C) (2 + v) := by
    intro v hv1 hv2 hs
    have hm1 := min_le_left δ1 (2 - z); have hm2 := min_le_right δ1 (2 - z)
    have g1 := h.signV hs (by linarith) (by linarith)
    have g2 := gR v hv1.le (by linarith)
    have := hiso v ⟨hs, by linarith, by linarith, by linarith⟩
      (by rw [abs_lt]; constructor <;> linarith)
    linarith
  -- `U`-holes accumulate at `z` from the right
  have accU : ∀ δ > 0, ∃ u ∈ Ioo z (z + δ), InSupp (Sbar C) u := by
    intro δ hδ
    have hm : 0 < min δ (min δ1 (2 - z)) := lt_min hδ (lt_min hδ1 (by linarith))
    obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = min δ (min δ1 (2 - z)) / 2 := ⟨_, rfl⟩
    have e1 := min_le_left δ (min δ1 (2 - z)); have e2 := min_le_right δ (min δ1 (2 - z))
    have e3 := min_le_left δ1 (2 - z); have e4 := min_le_right δ1 (2 - z)
    have h3 : 0 < δ' := by linarith
    have i := h.ident hz0.le (show z ≤ z + δ' by linarith) (by linarith)
    have fl : Sbar C (z + 2) = Sbar C (z + δ' + 2) := by
      apply eq_of_no_supp (Sbar_mono C) (Sbar_cont C) (by linarith)
      intro w hw hs
      exact noV (w - 2) (by linarith [hw.1]) (by linarith [hw.2])
        (by rwa [show 2 + (w - 2) = w by ring])
    have g := gR (z + δ') (by linarith) (by linarith)
    have hF : F C (z + δ') - F C z ≤ δ' / 2 := by unfold gam at g hgz; linarith
    obtain ⟨w, hw, hs⟩ := exists_supp_of_lt (Sbar_mono C) (Sbar_cont C)
      (show z ≤ z + δ' by linarith) (by linarith)
    exact ⟨w, ⟨hw.1, by linarith [hw.2]⟩, hs⟩
  have sU : InSupp (Sbar C) z := inSupp_of_near (Sbar_mono C) fun δ hδ => by
    obtain ⟨u, hu, hs⟩ := accU δ hδ
    exact ⟨u, by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2], hs⟩
  have eqUz : ∀ x y, 0 ≤ x → x ≤ y → y ≤ z →
      (F C y - F C x) + (F C (z - x) - F C (z - y)) = y - x :=
    fun x y hx hxy hy => h.eqU sU hz0.le hz2.le hgz hx hxy hy
  -- `f` nonincreasing on `(0, z)`
  have monoL := shift_anti_of_small (Ψ := F C) (F_monotone C) (fun a b hab => F_lip C hab) (u := z)
    (fun ε hε => by
      obtain ⟨u, hu, hs⟩ := accU (min ε (2 - z)) (lt_min hε (by linarith))
      have hu1 := hu.1; have hu2 := hu.2
      have m1 := min_le_left ε (2 - z); have m2 := min_le_right ε (2 - z)
      refine ⟨u - z, ⟨by linarith, by linarith⟩, fun x y hx hxy hy => ?_⟩
      have i1 := h.holeU hs (by linarith) (x := z - y) (y := z - x) (by linarith) (by linarith)
        (by linarith)
      have i2 := eqUz (z - y) (z - x) (by linarith) (by linarith) (by linarith)
      rw [show u - (z - y) = y + (u - z) by ring, show u - (z - x) = x + (u - z) by ring] at i1
      rw [show z - (z - y) = y by ring, show z - (z - x) = x by ring] at i2
      linarith)
  exact ⟨hz0, hz2, hgz, sU, sV, accU, accV, monoL, monoR⟩

end Setup

end EqAbs

end BridgePlan.Above
