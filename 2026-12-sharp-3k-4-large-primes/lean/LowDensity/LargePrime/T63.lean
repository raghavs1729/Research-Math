/-
(T63): Conjecture 1.2 of arXiv:2402.15028v1 (both tentative corrections, as formalised in
`Statement.lean`) holds for every prime `p ≥ p0T63` whenever `4p ≥ 63 (r + 3)`.

`p0T63 = max (p0B (1/3000)) 690000`, where `p0B` (`Sizes.lean`) is explicit in terms of mathlib's
triangle removal constant `SimpleGraph.triangleRemovalBound` (tower type).
-/
import LowDensity.LargePrime.Theorem1
import LowDensity.LargePrime.Sizes

open Finset
open scoped Pointwise

namespace LowDensityLib

/-- The transfer lemma (`lowDensityTarget_of_trio`) for an arbitrary condition `Q p r` on the
prime and the excess: the trio form under `Q` implies the pair form under `Q`. -/
theorem concl_of_trio_cond (Q : ℕ → ℤ → Prop)
    (h : ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)),
      Admissible A B C → Q p (trioR A B C) → Solved (trioR A B C) A B C) :
    ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), Hyp A B → Q p (excess A B) → Concl A B := by
  intro p _ A B hyp hQ
  obtain ⟨hA, hB, hne, hle, h1, h2⟩ := hyp
  have hcard := card_negCompl A B
  have hr : trioR A B (negCompl A B) = excess A B := by
    unfold trioR excess; rw [hcard]; ring
  have hCne : (negCompl A B).Nonempty := by
    unfold negCompl
    apply Finset.Nonempty.image
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hc
    exact hne hc
  have hav : Avoids A B (negCompl A B) := by
    intro a ha b hb c hc h0
    unfold negCompl at hc
    rw [Finset.mem_image] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    rw [Finset.mem_compl] at hx
    apply hx
    have : a + b = x := by linear_combination h0
    rw [← this]
    exact Finset.add_mem_add ha hb
  have hle' : (B.card : ℤ) ≤ A.card := by exact_mod_cast hle
  have hBge : (B.card : ℤ) ≥ excess A B + 3 + delta (excess A B) B A (negCompl A B) := by
    have : excess A B = ((A + B).card : ℤ) - A.card - B.card := rfl
    linarith
  have hCge : ((negCompl A B).card : ℤ) ≥
      excess A B + 3 + delta (excess A B) (negCompl A B) A B := by
    rw [hcard]; linarith
  have hAge : (A.card : ℤ) ≥ excess A B + 3 + delta (excess A B) A B (negCompl A B) := by
    have hd1 := delta_le_one (excess A B) A B (negCompl A B)
    have hdB := delta_nonneg (excess A B) B A (negCompl A B)
    rcases delta_cases (excess A B) A B (negCompl A B) with h0 | ⟨hr0, ht | ht⟩ | ⟨_, _, hb4, _⟩
    · rw [h0]; linarith
    · have := delta_eq_one (r := excess A B) (X := B) (Y := A) (Z := negCompl A B)
        (Or.inl ⟨hr0, Or.inl ht.symm⟩)
      linarith
    · have := delta_eq_one (r := excess A B) (X := negCompl A B) (Y := A) (Z := B)
        (Or.inl ⟨hr0, Or.inl ht.symm⟩)
      have hc : (A.card : ℤ) = (negCompl A B).card := by exact_mod_cast ht.card_eq
      linarith
    · linarith
  have adm : Admissible A B (negCompl A B) := by
    refine ⟨hA, hB, hCne, hav, ?_, ?_, ?_⟩ <;> rw [hr] <;> assumption
  have hs := h p A B (negCompl A B) adm (by rw [hr]; exact hQ)
  rw [hr] at hs
  exact hs

/-- The explicit threshold of (T63). -/
noncomputable def p0T63 : ℕ := max (p0B (1 / 3000)) 690000

/-- (T63), trio form. -/
theorem trio_T63 {p : ℕ} [Fact p.Prime] (hp : p0T63 ≤ p) (A B C : Finset (ZMod p))
    (hadm : Admissible A B C) (h63 : 63 * (trioR A B C + 3) ≤ 4 * (p : ℤ)) :
    Solved (trioR A B C) A B C := by
  by_contra hns
  obtain ⟨A', B', C', hext, hle⟩ := exists_extremal (⟨hadm, hns⟩ : Bad A B C)
  obtain ⟨A'', B'', C'', hext', hr, h1, h2⟩ := hext.exists_sorted
  -- every failure has `p < 230 (r + 3)` (the Lean theorem `trio_lowDensity_unconditional`)
  have h230 : (p : ℤ) < 230 * (trioR A'' B'' C'' + 3) := by
    by_contra hc
    push Not at hc
    exact hext'.bad.2 (trio_lowDensity_unconditional A'' B'' C'' hext'.bad.1 hc)
  have hp690 : 690000 ≤ p := le_trans (le_max_right _ _) hp
  have hR3000 : 3000 ≤ trioR A'' B'' C'' + 3 := by
    have : (690000 : ℤ) ≤ p := by exact_mod_cast hp690
    omega
  -- Theorem B with `ε = 1/3000`
  have hB := hext'.small_sides h1 h2 (1 / 3000) (by norm_num) (by norm_num)
    (le_trans (le_max_left _ _) hp)
  have hb : 3000 * (B''.card : ℝ) ≤ 3001 * ((trioR A'' B'' C'' : ℝ) + 3) := by linarith
  -- Corollary 2 of the Fourier argument
  have hlt := hext'.cor2 h1 h2 hR3000 hb
  rw [hr] at hlt
  have hle' : (trioR A' B' C' : ℝ) ≤ trioR A B C := by exact_mod_cast hle
  have h63' : 63 * ((trioR A B C : ℝ) + 3) ≤ 4 * p := by exact_mod_cast h63
  linarith

/-- (T63): Conjecture 1.2 of arXiv:2402.15028v1 for every prime `p ≥ p0T63` with
`4p ≥ 63 (r + 3)`, `r = |A + B| - |A| - |B|`. -/
theorem conjecture12_T63 (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hyp : Hyp A B)
    (hp : p0T63 ≤ p) (h63 : 63 * (excess A B + 3) ≤ 4 * (p : ℤ)) : Concl A B :=
  concl_of_trio_cond (fun p r => p0T63 ≤ p ∧ 63 * (r + 3) ≤ 4 * (p : ℤ))
    (fun _ _ A B C hadm hq => trio_T63 hq.1 A B C hadm hq.2) p A B hyp ⟨hp, h63⟩

end LowDensityLib

#print axioms LowDensityLib.concl_of_trio_cond
#print axioms LowDensityLib.trio_T63
#print axioms LowDensityLib.conjecture12_T63
