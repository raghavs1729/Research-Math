import P.Bridge.Windows.AboveEqual

/-!
# Above four: Lemma equalspans, step "Gaps" and step "Signs"

Tight spans `2, 2` and `E = 0` (`S` flat on `[4, L]`), full units, `2ε = L - 4`.
* `gaps`: some point `4 - t` (`0 ≤ t ≤ 2 - 2ε`) lies in `A_*` with `f_B = 0` on `(t, t + 2ε)`, or in
  `B_*` with `f_A = 0` there (w5 "Gaps": (D3) gives a point outside `[0,2]`; (D1) puts the ends of the
  span of the other side into the support of `s`, which lies in `[0,4]`).
* `sign_low`, `sign_high`: with `γ = 2F - x` (`F = F_A = F_B`), holes `u ∈ [0,2]` have `γ(u) ≤ 0`,
  holes `2 + v` have `γ(v) ≥ 0` (w5 "Signs").
-/

open Set

namespace BridgePlan.Above

/-- A support point of `S` is not inside an interval where `S` is flat. -/
lemma not_supp_of_flat (C : Cfg) {x lo hi : ℝ} (hlo : lo < x) (hhi : x < hi)
    (hflat : C.S hi = C.S lo) : ¬ InSupp C.S x := by
  intro hs
  have := hs (min (x - lo) (hi - x)) (lt_min (by linarith) (by linarith))
  have m1 := C.monoS (show lo ≤ x - min (x - lo) (hi - x) by linarith [min_le_left (x - lo) (hi - x)])
  have m2 := C.monoS (show x + min (x - lo) (hi - x) ≤ hi by linarith [min_le_right (x - lo) (hi - x)])
  linarith

/-- (D1) transports support points. -/
lemma supp_transport_A (C : Cfg) {x y : ℝ} (hx : x ∈ C.As) (hy : InSupp C.B y) :
    InSupp C.S (x + y) := by
  intro δ hδ
  have := C.domA x hx (x + y - δ) (x + y + δ) (by linarith)
  rw [show x + y + δ - x = y + δ by ring, show x + y - δ - x = y - δ by ring] at this
  linarith [hy δ hδ]

lemma supp_transport_B (C : Cfg) {x y : ℝ} (hx : x ∈ C.Bs) (hy : InSupp C.A y) :
    InSupp C.S (x + y) := supp_transport_A C.swap hx hy

/-- **Gaps.** -/
theorem gaps (C : Cfg) (hs : Spans C 2 2) (hE : C.S 4 - C.S 0 = 3) :
    ∃ t, 0 ≤ t ∧ t + (C.L - 4) ≤ 2 ∧
      ((4 - t ∈ C.As ∧ C.B (t + (C.L - 4)) = C.B t) ∨
        (4 - t ∈ C.Bs ∧ C.A (t + (C.L - 4)) = C.A t)) := by
  have hL := C.hL
  have Stot := C.perS 0
  rw [zero_add] at Stot
  have hflat : C.S C.L = C.S 4 := by linarith
  -- a point of `A_* ∪ B_*` outside `[0,2]` modulo `L`
  have hout : ∃ w, (w ∈ C.As ∨ w ∈ C.Bs) ∧ 2 < w ∧ w < C.L := by
    by_contra hne
    push Not at hne
    have cond : ∀ x, x ∈ C.As ∨ x ∈ C.Bs → ∃ j : ℤ, 0 ≤ ((1 : ℕ) : ℝ) * x + j * C.L ∧
        ((1 : ℕ) : ℝ) * x + j * C.L ≤ 0 + 2 := by
      intro x hx
      obtain ⟨j, hj1, hj2⟩ := C.rep 0 x
      have hx' : x + j * C.L ∈ C.As ∨ x + j * C.L ∈ C.Bs := by
        rcases hx with hx | hx
        · exact Or.inl (C.perAs x j hx)
        · exact Or.inr (C.perBs x j hx)
      have := hne _ hx'
      refine ⟨j, by push_cast; linarith, ?_⟩
      push_cast
      by_contra hgt; push Not at hgt
      exact absurd (this (by linarith)) (not_le.2 (by linarith))
    exact C.diam 1 le_rfl 0 2 0 2 (by norm_num) (by norm_num) (by linarith)
      (fun x hx => cond x (Or.inl hx)) (fun x hx => cond x (Or.inr hx))
  obtain ⟨w, hw, hw2, hwL⟩ := hout
  -- the two ends of the other span are support points of `S` at `w` and `w + 2`
  have key : InSupp C.S w ∧ InSupp C.S (w + 2) := by
    rcases hw with hw | hw
    · have h1 := supp_transport_A C hw hs.sB0
      have h2 := supp_transport_A C hw hs.sBb
      rw [add_zero] at h1; exact ⟨h1, h2⟩
    · have h1 := supp_transport_B C hw hs.sA0
      have h2 := supp_transport_B C hw hs.sAa
      rw [add_zero] at h1; exact ⟨h1, h2⟩
  have hw4 : w ≤ 4 := by
    by_contra hgt; push Not at hgt
    exact not_supp_of_flat C hgt hwL hflat key.1
  have hwL2 : C.L ≤ w + 2 := by
    by_contra hlt; push Not at hlt
    exact not_supp_of_flat C (show 4 < w + 2 by linarith) hlt hflat key.2
  refine ⟨4 - w, by linarith, by linarith, ?_⟩
  rw [show 4 - (4 - w) = w by ring]
  rcases hw with hw | hw
  · left
    refine ⟨hw, ?_⟩
    have := C.domA w hw 4 C.L (by linarith)
    rw [show C.L - w = 4 - w + (C.L - 4) by ring] at this
    have := C.monoB (show 4 - w ≤ 4 - w + (C.L - 4) by linarith)
    linarith
  · right
    refine ⟨hw, ?_⟩
    have := C.domB w hw 4 C.L (by linarith)
    rw [show C.L - w = 4 - w + (C.L - 4) by ring] at this
    have := C.monoA (show 4 - w ≤ 4 - w + (C.L - 4) by linarith)
    linarith

/-- **Signs**, holes in the span: `2F(u) ≤ u` (both primitives). -/
theorem sign_low (C : Cfg) {u : ℝ} (hu : InSupp (Sbar C) u) (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    (C.A u - C.A 0) + (C.B u - C.B 0) ≤ u := by
  have := hole_ineq C hu hu0 (by linarith [C.hL])
  rwa [sub_zero, sub_self] at this

/-- **Signs**, holes at `2 + v`: `v ≤ F_A(v) + F_B(v)`. -/
theorem sign_high (C : Cfg) (hs : Spans C 2 2) {v : ℝ} (hv : InSupp (Sbar C) (2 + v)) (hv0 : 0 ≤ v)
    (hv2 : v ≤ 2) : v ≤ (C.A v - C.A 0) + (C.B v - C.B 0) := by
  have := hole_ineq C hv hv2 (by linarith [C.hL])
  rw [show 2 + v - v = 2 by ring, show 2 + v - 2 = v by ring] at this
  have := hs.massA; have := hs.massB
  linarith

end BridgePlan.Above
