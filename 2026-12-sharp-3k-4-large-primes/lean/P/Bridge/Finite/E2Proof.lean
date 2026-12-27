import P.Bridge.Finite.E2Odd
import P.Bridge.Finite.E2EvenA
import P.Bridge.Finite.E2EvenB
import P.Bridge.Finite.W4bStatements

/-! # Lemma E2 (w4b.tex, `lem:w4b-E2`): proof -/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E2P

theorem even_norm {m α q : ℤ} {W : Finset ℤ} (h : E2P m α q W) (hev : q % 2 = 0)
    (hαq : 2 * α = q + m) : zruns W 1 ≤ 3 ∨ zruns (W.erase α) 4 ≤ 3 := by
  rcases lt_or_eq_of_le (show α ≤ m - 1 from h.α2) with e | e
  · exact .inl (h.even_b hev hαq e)
  · exact h.even_a hev hαq e

theorem main {m α q : ℤ} {W : Finset ℤ} (h : E2P m α q W) :
    zruns W 1 ≤ 3 ∨ zruns (W.erase α) 4 ≤ 3 := by
  have hm := h.hm; have hevm := h.even; have hq1 := h.q1; have hq2 := h.q2
  have hα1 := h.α1; have hα2 := h.α2
  rcases Int.emod_two_eq_zero_or_one q with hev | hodd
  swap
  · exact .inl (h.odd_main hodd)
  obtain ⟨⟨k, hk⟩, -, -⟩ := h.refl_even hev
  have hk' : k = 0 ∨ k = 1 := by
    have h1 : 0 < m * (k + 1) := by nlinarith
    have h2 : m * k < m * 2 := by nlinarith
    have : -1 < k := by by_contra hc; push Not at hc; nlinarith
    have : k < 2 := lt_of_mul_lt_mul_left h2 (by omega)
    omega
  rcases hk' with rfl | rfl
  · -- `2α = q`: reflect
    have h' := h.reflect hq1
    have := h'.even_norm (by omega) (by omega)
    rwa [← E1P.rf_erase, E1P.zruns_rf, E1P.zruns_rf] at this
  · exact h.even_norm hev (by linarith)

end E2P

theorem lemmaE2 : LemmaE2 := by
  intro a B α₀ q ha hB h0 h1 hm1 hm hc hα1 hα2 hαB hq0 hq2 hres hhole
  have hP : E2P (2 * a) α₀ q B := {
    hm := by omega, even := by omega, sub := hB, h0 := h0, h1 := h1, hm1 := hm1, hmm := hm,
    α1 := by omega, α2 := by omega, αW := hαB, q0 := hq0, q2 := by omega,
    card := by omega,
    miss := fun t ht e => ((hres _).1 (mem_image.2 ⟨t, ht, rfl⟩)).2.2 e,
    hole1 := fun s h1 h2 hs hq => hhole s h1 h2 hs hq }
  exact hP.main

end BridgePlan.Finite
