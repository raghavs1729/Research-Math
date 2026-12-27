import P.Bridge.Windows.AboveNR1
import P.Bridge.Windows.ProfileConvex

/-!
# Above four: Lemma noreversal, part 2 (the left half)

For a gap pair `(q,u)` (`b ≤ a`): points of `supp U` accumulate at `u` from the right (`accum`);
comparing (D2) at those points with equality at `u` makes `f` nonincreasing on `(0,u)` (`shift_left`,
via `shift_anti_of_small`: "monotonicity from shifts"); then `2F(x) - x` is positive on `(0,u)`
(chord inequality of `ProfileConvex`), so by (pe2) `supp U ∩ (0,u) = ∅` (`noU_left`).
-/

open Set

namespace BridgePlan.Above

/-- **Monotonicity from shifts.** Arbitrarily small shifts not increasing increments of a monotone
`1`-Lipschitz function on `[0,u]` give all shifts. -/
theorem shift_anti_of_small {Ψ : ℝ → ℝ} (hm : Monotone Ψ) (hl : ∀ x y, x ≤ y → Ψ y - Ψ x ≤ y - x)
    {u : ℝ} (hsmall : ∀ ε > 0, ∃ ρ ∈ Ioo 0 ε, ∀ x y, 0 ≤ x → x ≤ y → y + ρ ≤ u →
      Ψ (y + ρ) - Ψ (x + ρ) ≤ Ψ y - Ψ x) :
    ∀ t, 0 ≤ t → ∀ x y, 0 ≤ x → x ≤ y → y + t ≤ u → Ψ (y + t) - Ψ (x + t) ≤ Ψ y - Ψ x := by
  intro t ht x y hx hxy hyt
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨ρ, ⟨hρ0, hρδ⟩, hρ⟩ := hsmall δ hδ
  -- multiples of `ρ`
  have mult : ∀ j : ℕ, ∀ x y, 0 ≤ x → x ≤ y → y + j * ρ ≤ u →
      Ψ (y + j * ρ) - Ψ (x + j * ρ) ≤ Ψ y - Ψ x := by
    intro j
    induction j with
    | zero => intro x y _ _ _; simp
    | succ j ih =>
      intro x y hx hxy hy
      push_cast at hy ⊢
      have hj : (0 : ℝ) ≤ j * ρ := by positivity
      have h1 := hρ (x + j * ρ) (y + j * ρ) (by linarith) (by linarith) (by linarith)
      have h2 := ih x y hx hxy (by linarith)
      rw [show y + (j + 1) * ρ = y + j * ρ + ρ by ring, show x + (j + 1) * ρ = x + j * ρ + ρ by ring]
      linarith
  set j := ⌊t / ρ⌋₊
  have hj1 : (j : ℝ) * ρ ≤ t := by
    have := Nat.floor_le (div_nonneg ht hρ0.le); rwa [le_div_iff₀ hρ0] at this
  have hj2 : t < (j + 1) * ρ := by
    have := Nat.lt_floor_add_one (t / ρ); rwa [div_lt_iff₀ hρ0] at this
  have h1 := mult j x y hx hxy (by linarith)
  have h2 := hl (y + j * ρ) (y + t) (by linarith)
  have h3 := hm (show x + j * ρ ≤ x + t by linarith)
  linarith

namespace Kept

variable {C : Cfg} {a b : ℝ} (h : Kept C a b)
include h

/-- Accumulation of `supp U` at `u` from the right. -/
theorem accum {q u : ℝ} (hu : InSupp (PU C (a + b)) u) (hqu : q < u)
    (gU : ∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x) :
    ∀ ε > 0, ∃ u' ∈ Ioo u (u + ε), InSupp (PU C (a + b)) u' := by
  intro ε hε
  set ε' := min ε (u - q)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  have c := eq_of_no_supp (PU_mono C _) (PU_cont C _) hqu.le gU
  have h1 := hu ε' hε'
  have h2 := PU_mono C (a + b) (show q ≤ u - ε' by linarith [min_le_right ε (u - q)])
  have h3 := PU_mono C (a + b) (show u - ε' ≤ u by linarith)
  obtain ⟨x, hx, hs⟩ := exists_supp_of_lt (PU_mono C _) (PU_cont C _)
    (show u ≤ u + ε' by linarith) (by linarith)
  exact ⟨x, ⟨hx.1, by linarith [hx.2, min_le_left ε (u - q)]⟩, hs⟩

/-- `f` is nonincreasing on `(0,u)` for a gap pair. -/
theorem shift_left (hba : b ≤ a) {q u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hq : InSupp (PV C (a + b)) (b - q)) (hqu : q < u)
    (gU : ∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x)
    (gQ : ∀ x ∈ Ioo q u, ¬ InSupp (PV C (a + b)) (b - x)) :
    ∀ t, 0 ≤ t → ∀ x y, 0 ≤ x → x ≤ y → y + t ≤ u →
      C.A (y + t) - C.A (x + t) ≤ C.A y - C.A x := by
  obtain ⟨hab, -, -, -, -, -, e1, -⟩ := h.gap_facts hba hu hq hqu gU gQ
  obtain ⟨hu0, huh, hsu⟩ := h.supp_PU hu
  have hL := h.L4
  apply shift_anti_of_small C.monoA C.lipA
  intro ε hε
  obtain ⟨u', ⟨h1, h2⟩, hs'⟩ := h.accum hu hqu gU ε hε
  obtain ⟨-, hu'h, hsu'⟩ := h.supp_PU hs'
  refine ⟨u' - u, ⟨by linarith, by linarith⟩, fun x y hx hxy hy => ?_⟩
  have i1 := hole_ineq C hsu' (show x + (u' - u) ≤ y + (u' - u) by linarith)
    (by linarith [h.ha2, h.hb2])
  rw [show u' - (x + (u' - u)) = u - x by ring, show u' - (y + (u' - u)) = u - y by ring] at i1
  have i2 := hole_eq_sub C hsu (show 0 ≤ x from hx) hxy (show y ≤ u by linarith)
    (by linarith [h.ha2, h.hb2]) (by rw [sub_zero, sub_self]; linarith)
  linarith

/-- **No point of `supp U` in `(0,u)`.** -/
theorem noU_left (hba : b ≤ a) {q u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hq : InSupp (PV C (a + b)) (b - q)) (hqu : q < u)
    (gU : ∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x)
    (gQ : ∀ x ∈ Ioo q u, ¬ InSupp (PV C (a + b)) (b - x)) :
    ∀ x ∈ Ioo 0 u, ¬ InSupp (PU C (a + b)) x := by
  obtain ⟨hab, hσ, hd, hAuq, hBuq, eqAB, e1, e2⟩ := h.gap_facts hba hu hq hqu gU gQ
  subst hab
  have hsh := h.shift_left hba hu hq hqu gU gQ
  obtain ⟨hu0, huh, hsu⟩ := h.supp_PU hu
  obtain ⟨hv0, hvh, -⟩ := h.supp_PV hq
  have hL := h.L4
  set Δ := 2 - a with hΔ
  have hΔ0 : 0 < Δ := by
    have := h.hmin; rw [min_self] at this; simp only [Δ]; linarith
  have hua : u ≤ a := by linarith [h.hha]
  -- `F(u) = u/2`
  have hFu : C.A u - C.A 0 = u / 2 := by
    have := eqAB u hu0 hua; linarith
  -- `f = 1` on `(0, Δ)`
  have hFΔ : C.A Δ - C.A 0 = Δ := by
    have := hole_eq_sub C hsu le_rfl (show 0 ≤ Δ by linarith) (show Δ ≤ u by linarith)
      (by linarith [h.ha2]) (by rw [sub_zero, sub_self]; linarith)
    rw [sub_zero, show u - Δ = q by linarith, hBuq] at this
    linarith
  intro x hx hs
  have p := h.pe2U hs
  have hFx := eqAB x hx.1.le (by linarith [hx.2])
  rcases le_total x Δ with hxΔ | hxΔ
  · have := full_sub C.monoA C.lipA (show C.A Δ - C.A 0 = Δ - 0 by linarith) le_rfl hx.1.le hxΔ
    linarith [hx.1]
  · -- chord inequality for `m s t = (t - s) - (A t - A s)` on `[0,u]`
    have H : Windows.Profile.Hyp (fun s t => (t - s) - (C.A t - C.A s)) u :=
      { add := fun s t r _ _ _ _ => by ring
        nn := fun s t _ hst _ => by have := C.lipA s t hst; linarith
        len := fun s t _ hst _ => by have := C.monoA hst; linarith
        mono := fun s t h' hs hst hh ht => by
          have := hsh (t - s) (by linarith) s (s + h') hs (by linarith) (by linarith)
          rw [show s + h' + (t - s) = t + h' by ring, show s + (t - s) = t by ring] at this
          linarith }
    have ch := H.chord (show 0 ≤ Δ by linarith) hxΔ hx.2.le le_rfl
    set G := C.A x - C.A 0
    have hG1 : C.A x - C.A Δ = G - Δ := by simp only [G]; linarith
    have hG2 : C.A u - C.A x = u / 2 - G := by simp only [G]; linarith
    rw [hG1, hG2] at ch
    have key : G * (u - Δ) ≥ x * u / 2 + Δ * u / 2 - Δ * x := by nlinarith
    have hux : x < u := hx.2
    by_contra hcon
    have h2G : 2 * G ≤ x := by simp only [G]; linarith
    have := mul_le_mul_of_nonneg_right h2G (show (0 : ℝ) ≤ u - Δ by linarith)
    nlinarith

end Kept

end BridgePlan.Above
