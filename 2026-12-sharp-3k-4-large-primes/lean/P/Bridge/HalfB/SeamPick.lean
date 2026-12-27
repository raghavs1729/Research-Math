import P.Bridge.HalfB.SeamNeg

/-!
# Block `HalfB`: Proposition w8b-seam, Step 2 (counts) and the first paragraph of Step 3

At a negative lift (after `step2`): two tight sets `Y, Z` (`ψ = 0`) with `h_Y = h_Z`, `e_Y = e_Z`, and
`e_Y = 0` or (`e_Y = 1`, `e_X = 0`) — i.e. `y = z = R`, or `y = z = R + 1` and `x = R` (`R = r + 3`).
The arithmetic (`pick_arith`) uses only identity (d) of Lemma w8b-seamid with `ΣP = 0`, `α_V ≤ 0`,
`ψ_V ≥ 0`, `e_V ≥ 0`, `b ≥ 0` and the parity of `e`.
-/

open Finset

namespace BridgePlan.HalfB

open LowDensity

theorem pick_arith (h0 h1 h2 e0 e1 e2 s0 s1 s2 b : ℤ) (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hb : 0 ≤ b) (hpar : (e0 + e1 + e2) % 2 = 0)
    (a0 : (h0 + h1 + h2) - 3 * h0 + b - 1 + e0 + s1 + s2 ≤ 0)
    (a1 : (h0 + h1 + h2) - 3 * h1 + b - 1 + e1 + s0 + s2 ≤ 0)
    (a2 : (h0 + h1 + h2) - 3 * h2 + b - 1 + e2 + s0 + s1 ≤ 0) :
    (s1 = 0 ∧ s2 = 0 ∧ h1 = h2 ∧ e1 = e2 ∧ (e1 = 0 ∨ (e1 = 1 ∧ e0 = 0))) ∨
    (s0 = 0 ∧ s2 = 0 ∧ h0 = h2 ∧ e0 = e2 ∧ (e0 = 0 ∨ (e0 = 1 ∧ e1 = 0))) ∨
    (s0 = 0 ∧ s1 = 0 ∧ h0 = h1 ∧ e0 = e1 ∧ (e0 = 0 ∨ (e0 = 1 ∧ e2 = 0))) := by
  have hsum : 3 * b + (e0 + e1 + e2) + 2 * (s0 + s1 + s2) ≤ 3 := by linarith
  rcases le_total h0 h1 with c1 | c1 <;> rcases le_total h1 h2 with c2 | c2 <;>
    rcases le_total h0 h2 with c3 | c3 <;> omega

variable {p : ℕ} [Fact p.Prime]

/-- **Step 3, first paragraph**: two tight sets of equal count and size. -/
theorem two_tight [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hq : 16 * |c.q| ≤ N) (hq0 : c.q ≤ -1) :
    let K := c.toConfig
    (K.ss N 1 = 0 ∧ K.ss N 2 = 0 ∧ K.h N 1 = K.h N 2 ∧ K.e 1 = K.e 2 ∧
        (K.e 1 = 0 ∨ (K.e 1 = 1 ∧ K.e 0 = 0))) ∨
      (K.ss N 0 = 0 ∧ K.ss N 2 = 0 ∧ K.h N 0 = K.h N 2 ∧ K.e 0 = K.e 2 ∧
        (K.e 0 = 0 ∨ (K.e 0 = 1 ∧ K.e 1 = 0))) ∨
      (K.ss N 0 = 0 ∧ K.ss N 1 = 0 ∧ K.h N 0 = K.h N 1 ∧ K.e 0 = K.e 1 ∧
        (K.e 0 = 0 ∨ (K.e 0 = 1 ∧ K.e 2 = 0))) := by
  intro K
  obtain ⟨hP, hss, hal, -⟩ := step2 h hr c hl hf hq hq0
  obtain ⟨hw, -, -⟩ := neg_facts c hf hq hq0 (D_nonneg h c hl)
  have p0 : 0 ≤ K.P N 0 := by unfold Config.P; positivity
  have p1 : 0 ≤ K.P N 1 := by unfold Config.P; positivity
  have p2 : 0 ≤ K.P N 2 := by unfold Config.P; positivity
  simp only [Config.Ptot] at hP
  have i0 := K.a_identity hw 0; have i1 := K.a_identity hw 1; have i2 := K.a_identity hw 2
  simp only [Config.U, Config.Ptot, j3, k3, Fin.isValue, Fin.reduceAdd] at i0 i1 i2
  have hp2 : p ≠ 2 := by have := hf.Np; have := hf.N_pos; omega
  have hq' : K.q = c.q := rfl
  have a0 := hal 0; have a1 := hal 1; have a2 := hal 2
  exact pick_arith _ _ _ _ _ _ _ _ _ (-1 - c.q) (e_nonneg h c hl 0) (e_nonneg h c hl 1)
    (e_nonneg h c hl 2) (hss 0) (hss 1) (hss 2) (by omega) (esum_even K hp2)
    (by simp only [Config.h] at *; linarith) (by simp only [Config.h] at *; linarith)
    (by simp only [Config.h] at *; linarith)

end BridgePlan.HalfB
