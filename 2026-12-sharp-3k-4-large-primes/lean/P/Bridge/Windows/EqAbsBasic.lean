import P.Bridge.Windows.AboveEq1

/-!
# Lemma equalspans, analytic part (`EqualAbsStmt`): the setting

Hypotheses (`Setup C`): tight spans `[0,2]`, `[0,2]`, `E = 0`, and (pc1) for `A` and `B` (full units,
`L = 4 + 2ε`). Notation: `F x = A x - A 0` (`= ∫_0^x f`), `gam x = 2F(x) - x` (w5's `γ`, doubled).
Holes in `[0,2]` (support of `ℓ dx`) are support points `u` of `Sbar`; holes of `r₁ dx` are the
`v ∈ [0,2]` with `2 + v` a support point of `Sbar`.

* `AB`: `F_A = F_B` on `[0,2]`; `ident`: the equality `F + Λ + P = x` of (pc1);
* `signU`, `signV` (w5 "Signs"); `holeU`, `holeV`, `eqU`, `eqV`: (D2) at holes, with equality at
  holes where `gam` vanishes; `domF`: (D1) for `F`; `gapF` (w5 "Gaps");
* the reflection `x ↦ 2 - x` (`C.refl 2 2`) preserves `Setup` (`Setup.refl`), with
  `F ↦ 1 - F(2 - ·)`, `gam ↦ -gam(2 - ·)`, holes `q ↦ 4 - q`.
-/

open Set

namespace BridgePlan.Above

namespace EqAbs

/-- The hypotheses of `EqualAbsStmt`. -/
structure Setup (C : Cfg) : Prop where
  hs : Spans C 2 2
  hE : C.S 4 - C.S 0 = 3
  pA : Pc1 C C.A
  pB : Pc1 C C.B

/-- `F(x) = ∫_0^x f_A`. -/
def F (C : Cfg) (x : ℝ) : ℝ := C.A x - C.A 0

/-- `gam(x) = 2F(x) - x`. -/
def gam (C : Cfg) (x : ℝ) : ℝ := 2 * F C x - x

lemma F_mono (C : Cfg) {x y : ℝ} (h : x ≤ y) : F C x ≤ F C y := by
  unfold F; linarith [C.monoA h]

lemma F_monotone (C : Cfg) : Monotone (F C) := fun _ _ h => F_mono C h

lemma F_lip (C : Cfg) {x y : ℝ} (h : x ≤ y) : F C y - F C x ≤ y - x := by
  unfold F; linarith [C.lipA x y h]

lemma F_zero (C : Cfg) : F C 0 = 0 := by simp [F]

lemma F_cont (C : Cfg) : Continuous (F C) := C.contA.sub continuous_const

lemma gam_le (C : Cfg) {x y : ℝ} (h : x ≤ y) : gam C y - gam C x ≤ y - x := by
  unfold gam; linarith [F_lip C h]

lemma le_gam (C : Cfg) {x y : ℝ} (h : x ≤ y) : -(y - x) ≤ gam C y - gam C x := by
  unfold gam; linarith [F_mono C h]

lemma gam_zero (C : Cfg) : gam C 0 = 0 := by simp [gam, F]

lemma Sbar_refl (C : Cfg) (x : ℝ) : Sbar (C.refl 2 2) x = 4 - Sbar C (4 - x) := by
  unfold Sbar; rw [Cfg.refl_S, show (2 : ℝ) + 2 - x = 4 - x by ring]; ring

lemma inSupp_refl (C : Cfg) (q : ℝ) : InSupp (Sbar (C.refl 2 2)) q ↔ InSupp (Sbar C) (4 - q) := by
  simp only [InSupp, Sbar_refl]
  constructor
  · intro hh ε hε
    have := hh ε hε
    rw [show 4 - (q - ε) = 4 - q + ε by ring, show 4 - (q + ε) = 4 - q - ε by ring] at this
    linarith
  · intro hh ε hε
    have := hh ε hε
    rw [show 4 - (q - ε) = 4 - q + ε by ring, show 4 - (q + ε) = 4 - q - ε by ring]
    linarith

lemma As_refl (C : Cfg) (x : ℝ) : x ∈ (C.refl 2 2).As ↔ 2 - x ∈ C.As := Cfg.refl_As C 2 2 x
lemma Bs_refl (C : Cfg) (x : ℝ) : x ∈ (C.refl 2 2).Bs ↔ 2 - x ∈ C.Bs := Cfg.refl_Bs C 2 2 x

namespace Setup

variable {C : Cfg} (h : Setup C)
include h

lemma massA : C.A 2 - C.A 0 = 1 := h.hs.massA
lemma massB : C.B 2 - C.B 0 = 1 := h.hs.massB

lemma F_two : F C 2 = 1 := h.hs.massA

lemma gam_two : gam C 2 = 0 := by unfold gam; rw [h.F_two]; norm_num

/-- `F_A = F_B` on `[0,2]`. -/
lemma AB {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) : C.B v - C.B u = C.A v - C.A u := by
  have e1 := pc1_eq h.hs.massA h.hE h.pA hu huv hv
  have e2 := pc1_eq h.hs.massB h.hE h.pB hu huv hv
  linarith

/-- The identity `F + Λ + P = x` (equality in (pc1)). -/
lemma ident {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    (F C v - F C u) + (Sbar C v - Sbar C u) + (Sbar C (v + 2) - Sbar C (u + 2)) = v - u := by
  have e1 := pc1_eq h.hs.massA h.hE h.pA hu huv hv
  unfold F Sbar; linarith

/-- **Signs**, `U`-holes. -/
lemma signU {u : ℝ} (hu : InSupp (Sbar C) u) (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : gam C u ≤ 0 := by
  have := sign_low C hu hu0 hu2
  have e := h.AB le_rfl hu0 hu2
  unfold gam F; linarith

/-- **Signs**, `V`-holes. -/
lemma signV {v : ℝ} (hv : InSupp (Sbar C) (2 + v)) (hv0 : 0 ≤ v) (hv2 : v ≤ 2) : 0 ≤ gam C v := by
  have := sign_high C h.hs hv hv0 hv2
  have e := h.AB le_rfl hv0 hv2
  unfold gam F; linarith

/-- (D2) at a `U`-hole. -/
lemma holeU {u : ℝ} (hu : InSupp (Sbar C) u) (hu2 : u ≤ 2) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ u) : (F C y - F C x) + (F C (u - x) - F C (u - y)) ≤ y - x := by
  have := hole_ineq C hu hxy (by linarith [C.hL])
  have e := h.AB (show 0 ≤ u - y by linarith) (show u - y ≤ u - x by linarith) (by linarith)
  unfold F; linarith

/-- Equality in (D2) at a `U`-hole where `gam` vanishes. -/
lemma eqU {u : ℝ} (hu : InSupp (Sbar C) u) (hu0 : 0 ≤ u) (hu2 : u ≤ 2) (hg : gam C u = 0)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ u) :
    (F C y - F C x) + (F C (u - x) - F C (u - y)) = y - x := by
  have e0 := h.AB le_rfl hu0 hu2
  have := hole_eq_sub C hu hx hxy hy (show u ≤ 0 + C.L by linarith [C.hL]) (by
    simp only [sub_zero, sub_self]; unfold gam F at hg; linarith)
  have e := h.AB (show 0 ≤ u - y by linarith) (show u - y ≤ u - x by linarith) (by linarith)
  unfold F; linarith

/-- (D2) at a `V`-hole `2 + v`. -/
lemma holeV {v : ℝ} (hv : InSupp (Sbar C) (2 + v)) (hv0 : 0 ≤ v) {x y : ℝ} (hx : v ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 2) : (F C y - F C x) + (F C (2 + v - x) - F C (2 + v - y)) ≤ y - x := by
  have := hole_ineq C hv hxy (by linarith [C.hL])
  have e := h.AB (show 0 ≤ 2 + v - y by linarith) (show 2 + v - y ≤ 2 + v - x by linarith)
    (by linarith)
  unfold F; linarith

/-- Equality in (D2) at a `V`-hole `2 + v` where `gam` vanishes. -/
lemma eqV {v : ℝ} (hv : InSupp (Sbar C) (2 + v)) (hv0 : 0 ≤ v) (hv2 : v ≤ 2) (hg : gam C v = 0)
    {x y : ℝ} (hx : v ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    (F C y - F C x) + (F C (2 + v - x) - F C (2 + v - y)) = y - x := by
  have e0 := h.AB hv0 hv2 le_rfl
  have := hole_eq_sub C hv hx hxy hy (show (2 : ℝ) ≤ v + C.L by linarith [C.hL]) (by
    rw [show 2 + v - v = 2 by ring, show 2 + v - 2 = v by ring]
    have := h.massA; unfold gam F at hg; linarith)
  have e := h.AB (show 0 ≤ 2 + v - y by linarith) (show 2 + v - y ≤ 2 + v - x by linarith)
    (by linarith)
  unfold F; linarith

/-- (D1) for `F`. -/
lemma domF {x : ℝ} (hx : x ∈ C.As ∨ x ∈ C.Bs) {u v : ℝ} (huv : u ≤ v) (hu : 0 ≤ u - x)
    (hv : v - x ≤ 2) : F C (v - x) - F C (u - x) ≤ C.S v - C.S u := by
  rcases hx with hx | hx
  · have := C.domA x hx u v huv
    have e := h.AB hu (by linarith) hv
    unfold F; linarith
  · have := C.domB x hx u v huv
    unfold F; linarith

/-- **Gaps**, for `F`. -/
lemma gapF : ∃ t, 0 ≤ t ∧ t + (C.L - 4) ≤ 2 ∧ F C (t + (C.L - 4)) = F C t ∧
    (4 - t ∈ C.As ∨ 4 - t ∈ C.Bs) := by
  obtain ⟨t, ht0, ht2, hc | hc⟩ := gaps C h.hs h.hE
  · refine ⟨t, ht0, ht2, ?_, Or.inl hc.1⟩
    have e := h.AB ht0 (show t ≤ t + (C.L - 4) by linarith [C.hL]) ht2
    unfold F; linarith [hc.2]
  · exact ⟨t, ht0, ht2, by unfold F; linarith [hc.2], Or.inr hc.1⟩

/-! ### Reflection -/

lemma F_refl (x : ℝ) : F (C.refl 2 2) x = 1 - F C (2 - x) := by
  unfold F; rw [Cfg.refl_A, Cfg.refl_A, sub_zero]; have := h.massA; linarith

lemma gam_refl (x : ℝ) : gam (C.refl 2 2) x = - gam C (2 - x) := by
  unfold gam; rw [h.F_refl]; ring

/-- **The reflection preserves the hypotheses.** -/
theorem refl : Setup (C.refl 2 2) := by
  have hs := h.hs
  have eA : (C.refl 2 2).A = fun x => - C.A (2 - x) := funext (Cfg.refl_A C 2 2)
  have eB : (C.refl 2 2).B = fun x => - C.B (2 - x) := funext (Cfg.refl_B C 2 2)
  have eS : (C.refl 2 2).S = fun x => - C.S (4 - x) := funext fun x => by
    rw [Cfg.refl_S, show (2 : ℝ) + 2 - x = 4 - x by ring]
  refine ⟨⟨by norm_num, le_rfl, by norm_num, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [eA]; show -C.A (2 - 2) - -C.A (2 - 0) = 1
    rw [sub_self, sub_zero]; linarith [hs.massA]
  · rw [eB]; show -C.B (2 - 2) - -C.B (2 - 0) = 1
    rw [sub_self, sub_zero]; linarith [hs.massB]
  · rw [eA]; exact inSupp_neg (by rw [sub_zero]; exact hs.sAa)
  · rw [eA]; exact inSupp_neg' hs.sA0
  · rw [eB]; exact inSupp_neg (by rw [sub_zero]; exact hs.sBb)
  · rw [eB]; exact inSupp_neg' hs.sB0
  · rw [eS]; show -C.S (4 - 4) - -C.S (4 - 0) = 3
    rw [sub_self, sub_zero]; linarith [h.hE]
  · intro u v hu huv hv
    rw [eA, eS]
    show (v - u) + (-C.A (2 - v) - -C.A (2 - u)) ≤
      (-C.S (4 - v) - -C.S (4 - u)) + (-C.S (4 - (v + 2)) - -C.S (4 - (u + 2)))
    have := h.pA (2 - v) (2 - u) (by linarith) (by linarith) (by linarith)
    rw [show 4 - (v + 2) = 2 - v by ring, show 4 - (u + 2) = 2 - u by ring,
      show 4 - u = 2 - u + 2 by ring, show 4 - v = 2 - v + 2 by ring]
    linarith
  · intro u v hu huv hv
    rw [eB, eS]
    show (v - u) + (-C.B (2 - v) - -C.B (2 - u)) ≤
      (-C.S (4 - v) - -C.S (4 - u)) + (-C.S (4 - (v + 2)) - -C.S (4 - (u + 2)))
    have := h.pB (2 - v) (2 - u) (by linarith) (by linarith) (by linarith)
    rw [show 4 - (v + 2) = 2 - v by ring, show 4 - (u + 2) = 2 - u by ring,
      show 4 - u = 2 - u + 2 by ring, show 4 - v = 2 - v + 2 by ring]
    linarith

end Setup

end EqAbs

end BridgePlan.Above
