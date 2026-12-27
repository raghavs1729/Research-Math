import P.Bridge.HalfB.Facts

/-!
# Block `HalfB`: Lemma w8b-full (the middle is full), finite form

w8b-s4.tex, Lemma w8b-full. For a lifted extremal failure whose points are all core points
(`4x ≤ p + 4e`) or high points (`x ≥ L − e`), with `|2L − p| ≤ 2e'` and `|q| ≤ e''`: every integer
`w` with `A ≤ w ≤ p/4 − A`, `A = 3e + 3e' + e'' + 1`, lies in every side. (A missing `w` gives, by
saturation, `y + z = p + q − w`, which is no sum of two core points, of a core and a high point, or of two
high points.)
-/

open Finset LowDensity

namespace BridgePlan.HalfB

variable {p : ℕ} [Fact p.Prime]

/-- The arithmetic of Lemma w8b-full. -/
theorem mid_arith {p e e' q w Ly Lz y z : ℤ} (he : 0 ≤ e) (he' : 0 ≤ e')
    (hLy : |2 * Ly - p| ≤ 2 * e') (hLz : |2 * Lz - p| ≤ 2 * e')
    (hw1 : 3 * e + 3 * e' + |q| + 1 ≤ w) (hw2 : 4 * w ≤ p - 4 * (3 * e + 3 * e' + |q| + 1))
    (hy : 4 * y ≤ p + 4 * e ∨ Ly - e ≤ y) (hz : 4 * z ≤ p + 4 * e ∨ Lz - e ≤ z)
    (hy2 : y ≤ Ly) (hz2 : z ≤ Lz) (hs : y + z = p + q - w) : False := by
  rw [abs_le] at hLy hLz
  have hq := abs_nonneg q; have hq1 := le_abs_self q; have hq2 := neg_abs_le q
  rcases hy with hy | hy <;> rcases hz with hz | hz <;> omega

/-- **Lemma w8b-full**, finite form. -/
theorem mid_full {A B C : Finset (ZMod p)} (h : Extremal A B C) (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) {e e' : ℤ} (he : 0 ≤ e) (he' : 0 ≤ e')
    (hout : ∀ i, ∀ x ∈ c.S i, 4 * x ≤ p + 4 * e ∨ c.L i - e ≤ x)
    (hL : ∀ i, |2 * c.L i - p| ≤ 2 * e') {w : ℤ} (hw1 : 3 * e + 3 * e' + |c.q| + 1 ≤ w)
    (hw2 : 4 * w ≤ p - 4 * (3 * e + 3 * e' + |c.q| + 1)) (i : Fin 3) : w ∈ c.S i := by
  by_contra hw
  have hq := abs_nonneg c.q
  obtain ⟨y, hy, z, hz, ⟨k, hk⟩⟩ := sat_lift h c hl i w (by omega) (by omega) hw
  have by' := c.sub _ y hy; have bz' := c.sub _ z hz
  have hLy := hL (j3 i); have hLz := hL (k3 i)
  rw [abs_le] at hLy hLz
  have hq1 := le_abs_self c.q; have hq2 := neg_abs_le c.q
  -- `y + z = p + q − w`
  have hk1 : k = 1 := by
    rcases lt_trichotomy k 1 with h1 | h1 | h1
    · have : (p : ℤ) * k ≤ p * 0 := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    · exact h1
    · have : (p : ℤ) * 2 ≤ p * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
  subst hk1
  exact mid_arith he he' (hL (j3 i)) (hL (k3 i)) hw1 hw2 (hout _ y hy) (hout _ z hz) by'.2 bz'.2
    (by linarith)

end BridgePlan.HalfB
