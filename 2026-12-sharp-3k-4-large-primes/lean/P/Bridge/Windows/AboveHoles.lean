import P.Bridge.Windows.AboveKept

/-!
# Above four: holes (w5, the hole bullets and (pe2))

Under `Kept C a b` (`D = a + b`, `h = D - 2`):
* `hole_low`: a hole `q ∈ [0, min(a,b)]` has `q ≤ h`; `hole_high`: a hole `q ∈ [max(a,b), D]` has
  `q ≥ 2`; `strip`: no hole mass between `b` and `a`;
* `flat_mid`: `Sbar` is constant on `[h, 2]`;
* `PU`, `PV`: primitives of `U = (1-s) 1_{(0,h)}` and `V(x) = (1 - s(D-x)) 1_{(0,h)}`; their support
  points are holes (`supp_PU`, `supp_PV`); `PU h + PV h = D - σ`, `σ = S(D) - S(0)` (`UV_total`);
* `pe2U`, `pe2V`: w5 (pe2).
-/

open Set

namespace BridgePlan.Above

/-- Clamp to `[0, h]`. -/
def clamp (h x : ℝ) : ℝ := max 0 (min x h)

lemma clamp_mono (h : ℝ) : Monotone (clamp h) := fun x y hxy =>
  max_le_max le_rfl (min_le_min hxy le_rfl)

lemma clamp_of_mem {h x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ h) : clamp h x = x := by
  unfold clamp; rw [min_eq_left h1, max_eq_right h0]

lemma clamp_nonneg (h x : ℝ) : 0 ≤ clamp h x := le_max_left _ _

lemma clamp_le {h x : ℝ} (hh : 0 ≤ h) : clamp h x ≤ h := max_le hh (min_le_right _ _)

lemma clamp_of_le {h x : ℝ} (hx : x ≤ 0) : clamp h x = 0 := by
  unfold clamp; exact max_eq_left ((min_le_left _ _).trans hx)

lemma clamp_of_ge {h x : ℝ} (hh : 0 ≤ h) (hx : h ≤ x) : clamp h x = h := by
  unfold clamp; rw [min_eq_right hx, max_eq_right hh]

lemma clamp_cont (h : ℝ) : Continuous (clamp h) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Increments under the clamp are dominated. -/
lemma clamp_sub_le (h : ℝ) {x y : ℝ} (hxy : x ≤ y) : clamp h y - clamp h x ≤ y - x := by
  unfold clamp; simp only [min_def, max_def]; split_ifs <;> linarith

/-- Primitive of `U`. -/
def PU (C : Cfg) (D : ℝ) (x : ℝ) : ℝ := Sbar C (clamp (D - 2) x) - Sbar C 0

/-- Primitive of `V`. -/
def PV (C : Cfg) (D : ℝ) (x : ℝ) : ℝ := Sbar C D - Sbar C (D - clamp (D - 2) x)

lemma PU_mono (C : Cfg) (D : ℝ) : Monotone (PU C D) := fun x y hxy => by
  unfold PU; linarith [Sbar_mono C (clamp_mono (D - 2) hxy)]

lemma PV_mono (C : Cfg) (D : ℝ) : Monotone (PV C D) := fun x y hxy => by
  unfold PV; linarith [Sbar_mono C (show D - clamp (D - 2) y ≤ D - clamp (D - 2) x by
    linarith [clamp_mono (D - 2) hxy])]

lemma PU_cont (C : Cfg) (D : ℝ) : Continuous (PU C D) :=
  ((Sbar_cont C).comp (clamp_cont _)).sub continuous_const

lemma PV_cont (C : Cfg) (D : ℝ) : Continuous (PV C D) :=
  continuous_const.sub ((Sbar_cont C).comp (continuous_const.sub (clamp_cont _)))

/-- `t ↦ t - Ψ t` is monotone for a `1`-Lipschitz `Ψ`. -/
lemma sub_mono_of_lip {Ψ : ℝ → ℝ} (hl : ∀ x y, x ≤ y → Ψ y - Ψ x ≤ y - x) {x y x' y' : ℝ}
    (h1 : x ≤ x') (h2 : x' ≤ y') (h3 : y' ≤ y) : (y' - Ψ y') - (x' - Ψ x') ≤ (y - Ψ y) - (x - Ψ x) := by
  have := hl x x' h1; have := hl y' y h3; linarith

namespace Kept

variable {C : Cfg} {a b : ℝ} (h : Kept C a b)
include h

lemma hD : a + b ≤ 4 := by linarith [h.ha2, h.hb2]
lemma hh0 : 0 ≤ a + b - 2 := by linarith [h.ha1, h.hb1]
lemma hha : a + b - 2 ≤ a := by linarith [h.hb2]
lemma hhb : a + b - 2 ≤ b := by linarith [h.ha2]

/-- A hole in `[0, min(a,b)]` is at most `h`. -/
lemma hole_low {q : ℝ} (hq : InSupp (Sbar C) q) (h0 : 0 ≤ q) (hqa : q ≤ a) (hqb : q ≤ b) :
    q ≤ a + b - 2 := by
  have h1 := hole_ineq C hq h0 (by linarith [h.L4, h.ha2])
  rw [sub_zero, sub_self] at h1
  have := C.lipA q a hqa; have := C.lipB q b hqb
  have := h.massA; have := h.massB
  linarith

/-- A hole in `[max(a,b), D]` is at least `2`. -/
lemma hole_high {q : ℝ} (hq : InSupp (Sbar C) q) (hqa : a ≤ q) (hqb : b ≤ q) (hqD : q ≤ a + b) :
    2 ≤ q := by
  have h1 := hole_ineq C hq (show q - b ≤ a by linarith) (by linarith [h.L4, h.ha2])
  rw [show q - (q - b) = b by ring] at h1
  have := C.lipA 0 (q - b) (by linarith); have := C.lipB 0 (q - a) (by linarith)
  have := h.massA; have := h.massB
  have := C.monoA (show q - b ≤ a by linarith)
  linarith

/-- **The strip**: for `b ≤ a`, no hole mass on `[b, a]`. -/
lemma strip (hba : b ≤ a) : Sbar C b = Sbar C a := by
  -- a hole in `(b, a)` forces `a = 2` and fullness of `A` on `[q, a]` and equality in (D2)
  have key : ∀ q, InSupp (Sbar C) q → b < q → q < a →
      a = 2 ∧ C.A a - C.A q = a - q ∧
        (C.A q - C.A (q - b)) + (C.B (q - (q - b)) - C.B (q - q)) = q - (q - b) := by
    intro q hq hbq hqa
    have ha2 := h.ha2; have hb1 := h.hb1; have hL := h.L4
    have h1 := hole_ineq C hq (show q - b ≤ q by linarith) (by linarith)
    have l1 := C.lipA 0 (q - b) (by linarith); have l2 := C.lipA q a hqa.le
    have m0 := C.monoA (show 0 ≤ q - b by linarith)
    have hA := h.massA; have hB := h.massB
    rw [show q - (q - b) = b by ring, sub_self] at h1 ⊢
    refine ⟨by linarith [h.ha2], by linarith, by linarith⟩
  have two : ∀ q q', InSupp (Sbar C) q → InSupp (Sbar C) q' → b < q → q < q' → q' < a → False := by
    intro q q' hq hq' hbq hqq' hq'a
    obtain ⟨ha2, hfull, -⟩ := key q hq hbq (by linarith)
    obtain ⟨-, -, heq'⟩ := key q' hq' (by linarith) hq'a
    have hsub := hole_eq_sub C hq' (show q' - b ≤ q by linarith [h.hb1]) hqq'.le le_rfl
      (by linarith [h.L4]) heq'
    have hAq : C.A q' - C.A q = q' - q :=
      full_sub C.monoA C.lipA hfull le_rfl hqq'.le hq'a.le
    have := h.B_pos0 ha2 (show 0 < q' - q by linarith)
    rw [sub_self] at hsub
    linarith
  rcases hba.lt_or_eq with hlt | heq
  swap; · rw [heq]
  by_cases hex : ∃ q ∈ Ioo b a, InSupp (Sbar C) q
  · obtain ⟨q0, hq0, hs0⟩ := hex
    apply eq_of_supp_finite (Sbar_mono C) (Sbar_cont C) {q0} hba
    intro x hx hs
    rw [Finset.mem_singleton]
    rcases lt_trichotomy x q0 with h1 | h1 | h1
    · exact (two x q0 hs hs0 hx.1 h1 hq0.2).elim
    · exact h1
    · exact (two q0 x hs0 hs hq0.1 h1 hx.2).elim
  · push Not at hex
    exact eq_of_no_supp (Sbar_mono C) (Sbar_cont C) hba hex

/-- `Sbar` is constant on `[h, 2]`. -/
lemma flat_mid : Sbar C (a + b - 2) = Sbar C 2 := by
  have core : ∀ {C : Cfg} {a b : ℝ}, Kept C a b → b ≤ a → Sbar C (a + b - 2) = Sbar C 2 := by
    intro C a b h hba
    have e1 : Sbar C (a + b - 2) = Sbar C b := by
      apply eq_of_no_supp (Sbar_mono C) (Sbar_cont C) h.hhb
      intro x hx hs
      have := h.hole_low hs (by linarith [hx.1, h.hh0]) (by linarith [hx.2]) hx.2.le
      linarith [hx.1]
    have e2 := h.strip hba
    have e3 : Sbar C a = Sbar C 2 := by
      apply eq_of_no_supp (Sbar_mono C) (Sbar_cont C) h.ha2
      intro x hx hs
      have := h.hole_high hs hx.1.le (by linarith [hx.1]) (by linarith [hx.2, h.hb1])
      linarith [hx.2]
    rw [e1, e2, e3]
  rcases le_total b a with hba | hab
  · exact core h hba
  · have := core h.swap hab
    rwa [add_comm b a] at this

lemma supp_PU {u : ℝ} (hu : InSupp (PU C (a + b)) u) :
    0 ≤ u ∧ u ≤ a + b - 2 ∧ InSupp (Sbar C) u := by
  have hh0 := h.hh0
  have lo : 0 ≤ u := by
    by_contra hlt; push Not at hlt
    have := hu (-u) (by linarith)
    unfold PU at this
    rw [clamp_of_le (by linarith), clamp_of_le (by linarith)] at this
    exact lt_irrefl _ this
  have hi : u ≤ a + b - 2 := by
    by_contra hlt; push Not at hlt
    have := hu (u - (a + b - 2)) (by linarith)
    unfold PU at this
    rw [clamp_of_ge hh0 (by linarith), clamp_of_ge hh0 (by linarith)] at this
    exact lt_irrefl _ this
  refine ⟨lo, hi, fun ε hε => ?_⟩
  have := hu ε hε
  unfold PU at this
  have m1 := Sbar_mono C (show clamp (a + b - 2) (u + ε) ≤ u + ε from
    (max_le (by linarith) ((min_le_left _ _))))
  have m2 := Sbar_mono C (show u - ε ≤ clamp (a + b - 2) (u - ε) from
    le_max_of_le_right (le_min le_rfl (by linarith)))
  linarith

lemma supp_PV {v : ℝ} (hv : InSupp (PV C (a + b)) v) :
    0 ≤ v ∧ v ≤ a + b - 2 ∧ InSupp (Sbar C) (a + b - v) := by
  have hh0 := h.hh0
  have lo : 0 ≤ v := by
    by_contra hlt; push Not at hlt
    have := hv (-v) (by linarith)
    unfold PV at this
    rw [clamp_of_le (by linarith), clamp_of_le (by linarith)] at this
    exact lt_irrefl _ this
  have hi : v ≤ a + b - 2 := by
    by_contra hlt; push Not at hlt
    have := hv (v - (a + b - 2)) (by linarith)
    unfold PV at this
    rw [clamp_of_ge hh0 (by linarith), clamp_of_ge hh0 (by linarith)] at this
    exact lt_irrefl _ this
  refine ⟨lo, hi, fun ε hε => ?_⟩
  have := hv ε hε
  unfold PV at this
  have m1 := Sbar_mono C (show a + b - v - ε ≤ a + b - clamp (a + b - 2) (v + ε) by
    linarith [show clamp (a + b - 2) (v + ε) ≤ v + ε from max_le (by linarith) (min_le_left _ _)])
  have m2 := Sbar_mono C (show a + b - clamp (a + b - 2) (v - ε) ≤ a + b - v + ε by
    linarith [show v - ε ≤ clamp (a + b - 2) (v - ε) from
      le_max_of_le_right (le_min le_rfl (by linarith))])
  linarith

/-- `∫ (U + V) = D - σ`. -/
lemma UV_total : PU C (a + b) (a + b - 2) + PV C (a + b) (a + b - 2) =
    (a + b) - (C.S (a + b) - C.S 0) := by
  unfold PU PV
  rw [clamp_of_mem h.hh0 le_rfl, show a + b - (a + b - 2) = 2 by ring, h.flat_mid]
  unfold Sbar; ring

/-- (pe2) for `U`. -/
lemma pe2U {u : ℝ} (hu : InSupp (PU C (a + b)) u) :
    (C.A u - C.A 0) + (C.B u - C.B 0) ≤ u := by
  obtain ⟨h0, hu1, hs⟩ := h.supp_PU hu
  have := hole_ineq C hs h0 (by linarith [h.L4, h.hb2, h.ha2])
  rwa [sub_zero, sub_self] at this

/-- (pe2) for `V`. -/
lemma pe2V {v : ℝ} (hv : InSupp (PV C (a + b)) v) :
    2 - v ≤ (C.A (a - v) - C.A 0) + (C.B (b - v) - C.B 0) := by
  obtain ⟨h0, hvh, hs⟩ := h.supp_PV hv
  have := hole_ineq C hs (show a - v ≤ a by linarith) (by linarith [h.L4, h.hb2, h.ha2])
  rw [show a + b - v - (a - v) = b by ring, show a + b - v - a = b - v by ring,
    show a - (a - v) = v by ring] at this
  have := h.massA; have := h.massB
  linarith

end Kept

end BridgePlan.Above
