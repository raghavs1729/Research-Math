import P.Bridge.Finite.W4bStatements

/-! # Lemma `lem:w4b-noheight` (proved) -/

open Finset

namespace BridgePlan.Finite

theorem lemmaNoHeight : LemmaNoHeight := by
  intro m A B n hm h0 hmA hn hR ⟨f, g, hfg, hnc⟩
  obtain ⟨c, μ, ν, hf, hg⟩ := hR (fun x => f x) (fun y => g y) (by
    intro x hx x' hx' y hy y' hy' h
    exact hfg x hx x' hx' y hy y' hy' (by rw [h]))
  have hcast : ((m : ℤ) : ZMod n) = ((0 : ℤ) : ZMod n) := by
    rw [Int.cast_zero]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd m n).2 hn
  have h1 := hf m hmA
  have h2 := hf 0 h0
  simp only [hcast, Int.cast_zero, mul_zero, zero_add] at h1 h2
  have hc : c = 0 := by
    have : c * (m : ℚ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (by exact_mod_cast h) hm.ne'
  subst hc
  rcases hnc with ⟨x, hx, x', hx', hne⟩ | ⟨y, hy, y', hy', hne⟩
  · exact hne (by rw [hf x hx, hf x' hx']; ring)
  · exact hne (by rw [hg y hy, hg y' hy']; ring)

end BridgePlan.Finite
