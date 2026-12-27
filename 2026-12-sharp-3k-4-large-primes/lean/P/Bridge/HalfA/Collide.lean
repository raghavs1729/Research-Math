import P.Bridge.HalfA.Height

-- ===== Collide =====

/-!
# Every pair of sides collides (G Prop 2.11 (5) ⇒ (1), through `NoIntIsoStmt`)

For a lifted extremal failure, every pair of sides has a sum `s` with `s` and `s + p` both integer sums:
otherwise the lifts are a Freiman isomorphism of the pair onto integers (sums lie in `[0, 2p)`, so
modular equality of sums is integer equality or a difference of `p`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

open LowDensity

/-- **A collision on every pair.** -/
theorem collision_exists (hni : NoIntIsoStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 1 ≤ trioR A B C)
    (i : Fin 3) :
    ∃ s ∈ c.S (i + 1) + c.S (i + 2), s + (p : ℤ) ∈ c.S (i + 1) + c.S (i + 2) := by
  by_contra hno
  push Not at hno
  obtain ⟨hE', hr'⟩ := extremal_at hE i
  obtain ⟨d, hd, t, hX, -⟩ := hc
  have hLlt := c.L_lt
  have huniq : ∀ j, ∀ s ∈ c.S j, ∀ s' ∈ c.S j, d * (s : ZMod p) + t j = d * (s' : ZMod p) + t j → s = s' := by
    intro j s hs s' hs' h
    have h1 : (s : ZMod p) = s' := mul_left_cancel₀ hd (add_right_cancel h)
    rw [ZMod.intCast_eq_intCast_iff'] at h1
    have := c.sub j s hs; have := c.sub j s' hs'; have := hLlt j
    rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h1
  classical
  let f : Fin 3 → ZMod p → ℤ := fun j a =>
    if h : ∃ s ∈ c.S j, d * (s : ZMod p) + t j = a then h.choose else 0
  have hf : ∀ j, ∀ s ∈ c.S j, f j (d * (s : ZMod p) + t j) = s := by
    intro j s hs
    have hex : ∃ s' ∈ c.S j, d * (s' : ZMod p) + t j = d * (s : ZMod p) + t j := ⟨s, hs, rfl⟩
    simp only [f, dif_pos hex]
    have := hex.choose_spec
    exact huniq j _ this.1 s hs this.2
  -- modular equality of sums is integer equality
  have key : ∀ s1 ∈ c.S (i + 1), ∀ s1' ∈ c.S (i + 1), ∀ s2 ∈ c.S (i + 2), ∀ s2' ∈ c.S (i + 2),
      ((p : ℤ) ∣ (s1 + s2) - (s1' + s2') ↔ s1 + s2 = s1' + s2') := by
    intro s1 h1 s1' h1' s2 h2 s2' h2'
    constructor
    · rintro ⟨m, hm⟩
      have b1 := c.sub _ s1 h1; have b1' := c.sub _ s1' h1'; have b2 := c.sub _ s2 h2
      have b2' := c.sub _ s2' h2'
      have l1 := hLlt (i + 1); have l2 := hLlt (i + 2)
      have hm1 : m = -1 ∨ m = 0 ∨ m = 1 := by
        have hp0 : (0 : ℤ) < p := by omega
        have : -2 < m := by nlinarith
        have : m < 2 := by nlinarith
        omega
      rcases hm1 with rfl | rfl | rfl
      · exact absurd (Finset.add_mem_add h1' h2') (hno _ (Finset.add_mem_add h1 h2) |> fun h => by
          rw [show s1 + s2 + (p : ℤ) = s1' + s2' by linarith] at h; exact h)
      · linarith
      · exact absurd (Finset.add_mem_add h1 h2) (hno _ (Finset.add_mem_add h1' h2') |> fun h => by
          rw [show s1' + s2' + (p : ℤ) = s1 + s2 by linarith] at h; exact h)
    · intro h; rw [h, sub_self]; exact dvd_zero _
  apply hni p _ _ _ hE' (by rw [hr']; exact hr) (f (i + 1)) (f (i + 2))
  · intro a ha a' ha' heq
    rw [hX (i + 1)] at ha ha'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ha; obtain ⟨s', hs', rfl⟩ := mem_image.1 ha'
    rw [hf _ s hs, hf _ s' hs'] at heq
    rw [heq]
  · intro a ha a' ha' heq
    rw [hX (i + 2)] at ha ha'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ha; obtain ⟨s', hs', rfl⟩ := mem_image.1 ha'
    rw [hf _ s hs, hf _ s' hs'] at heq
    rw [heq]
  · intro a ha a' ha' b hb b' hb'
    rw [hX (i + 1)] at ha ha'; rw [hX (i + 2)] at hb hb'
    obtain ⟨s1, h1, rfl⟩ := mem_image.1 ha; obtain ⟨s1', h1', rfl⟩ := mem_image.1 ha'
    obtain ⟨s2, h2, rfl⟩ := mem_image.1 hb; obtain ⟨s2', h2', rfl⟩ := mem_image.1 hb'
    rw [hf _ s1 h1, hf _ s1' h1', hf _ s2 h2, hf _ s2' h2', ← key s1 h1 s1' h1' s2 h2 s2' h2']
    constructor
    · intro h
      have h' : d * ((s1 + s2 : ℤ) : ZMod p) = d * ((s1' + s2' : ℤ) : ZMod p) := by
        push_cast; linear_combination h
      have h'' := mul_left_cancel₀ hd h'
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h''
      obtain ⟨m, hm⟩ := h''
      exact ⟨-m, by linarith⟩
    · rintro ⟨m, hm⟩
      have : ((s1 + s2 : ℤ) : ZMod p) = ((s1' + s2' : ℤ) : ZMod p) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact ⟨-m, by linarith⟩
      push_cast at this
      linear_combination d * this

end BridgePlan.HalfA
