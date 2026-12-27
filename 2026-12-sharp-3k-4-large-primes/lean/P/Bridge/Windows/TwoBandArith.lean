import P.Bridge.Windows.TwoBand

/-!
# The two-band case, the arithmetic of the traces (w5: "`w ∈ D`, or `a = 2/3` and `w = 8/3`")

In the case `τ' = 2τ` (so `L = 1/4 + τ`, `D₀ + D₀ = [0, 1/4 + 2τ] ∪ [4τ, 1/2 + 2τ]`, `τ > 1/8`), a
phase `φ` with `φ + D₀ ⊆ D₀ + D₀` (mod 1) lies in `D₀`, or `τ = 1/6` and `φ = 2/3`.
-/

open Set

namespace BridgePlan.Windows

lemma b1_arith {τ φ : ℝ} (hτ8 : 1 / 8 < τ) (hτ4 : τ < 1 / 4) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (h : ∀ d, d ∈ Icc 0 τ ∪ Icc (2 * τ) (1 / 4 + τ) →
      (φ + d < 1 ∧ φ + d ∈ SS (1 / 4 + τ) τ (2 * τ)) ∨ 1 ≤ φ + d) :
    φ ∈ Icc 0 τ ∪ Icc (2 * τ) (1 / 4 + τ) ∨ (τ = 1 / 6 ∧ φ = 2 / 3) := by
  have notSS : ∀ x, x < 1 → (1 / 4 + 2 * τ < x ∧ x < 4 * τ) ∨ 1 / 2 + 2 * τ < x →
      x ∉ SS (1 / 4 + τ) τ (2 * τ) := by
    rintro x hx1 hx ((hS | hS) | hS) <;> rcases hx with hx | hx <;>
      first | linarith [hS.1, hS.2, hx.1, hx.2] | linarith [hS.1, hS.2, hx]
  have contra : ∀ d, d ∈ Icc 0 τ ∪ Icc (2 * τ) (1 / 4 + τ) → φ + d < 1 →
      (1 / 4 + 2 * τ < φ + d ∧ φ + d < 4 * τ) ∨ 1 / 2 + 2 * τ < φ + d → False := by
    intro d hd hlt hgap
    rcases h d hd with ⟨-, hS⟩ | hge
    · exact notSS _ hlt hgap hS
    · linarith
  by_cases c1 : φ ≤ τ
  · exact Or.inl (Or.inl ⟨hφ0, c1⟩)
  push_neg at c1
  by_cases c2 : φ < 2 * τ
  · exfalso
    set lo := max (2 * τ) (1 / 4 + 2 * τ - φ)
    set hi := min (1 / 4 + τ) (4 * τ - φ)
    have hlh : lo < hi := by
      apply max_lt <;> apply lt_min <;> linarith
    have l1 := le_max_left (2 * τ) (1 / 4 + 2 * τ - φ)
    have l2 := le_max_right (2 * τ) (1 / 4 + 2 * τ - φ)
    have u1 := min_le_left (1 / 4 + τ) (4 * τ - φ)
    have u2 := min_le_right (1 / 4 + τ) (4 * τ - φ)
    exact contra ((lo + hi) / 2) (Or.inr ⟨by linarith, by linarith⟩) (by linarith)
      (Or.inl ⟨by linarith, by linarith⟩)
  push_neg at c2
  by_cases c3 : φ ≤ 1 / 4 + τ
  · exact Or.inl (Or.inr ⟨c2, c3⟩)
  push_neg at c3
  by_cases c4 : φ ≤ 1 / 4 + 2 * τ
  · exfalso
    set lo := max 0 (1 / 4 + 2 * τ - φ)
    set hi := min τ (4 * τ - φ)
    have hlh : lo < hi := by
      apply max_lt <;> apply lt_min <;> linarith
    have l1 := le_max_left 0 (1 / 4 + 2 * τ - φ)
    have l2 := le_max_right 0 (1 / 4 + 2 * τ - φ)
    have u1 := min_le_left τ (4 * τ - φ)
    have u2 := min_le_right τ (4 * τ - φ)
    exact contra ((lo + hi) / 2) (Or.inl ⟨by linarith, by linarith⟩) (by linarith)
      (Or.inl ⟨by linarith, by linarith⟩)
  push_neg at c4
  by_cases c5 : φ < 4 * τ
  · exfalso
    exact contra 0 (Or.inl ⟨le_rfl, by linarith⟩) (by linarith) (Or.inl ⟨by linarith, by linarith⟩)
  push_neg at c5
  by_cases c6 : φ ≤ 1 / 2 + 2 * τ
  · by_cases c7 : φ ≤ 1 / 2 + τ
    · rcases h (2 * τ) (Or.inr ⟨le_rfl, by linarith⟩) with ⟨hlt, hS⟩ | hge
      · exact absurd hS (notSS _ hlt (Or.inr (by linarith)))
      · right
        have h1 : τ = 1 / 6 := le_antisymm (by linarith) (by linarith)
        exact ⟨h1, le_antisymm (by linarith) (by linarith)⟩
    · exfalso
      push_neg at c7
      set lo := max 0 (1 / 2 + 2 * τ - φ)
      set hi := min τ (1 - φ)
      have hlh : lo < hi := by
        apply max_lt <;> apply lt_min <;> linarith
      have l1 := le_max_left 0 (1 / 2 + 2 * τ - φ)
      have l2 := le_max_right 0 (1 / 2 + 2 * τ - φ)
      have u1 := min_le_left τ (1 - φ)
      have u2 := min_le_right τ (1 - φ)
      exact contra ((lo + hi) / 2) (Or.inl ⟨by linarith, by linarith⟩) (by linarith)
        (Or.inr (by linarith))
  · exfalso
    push_neg at c6
    exact contra 0 (Or.inl ⟨le_rfl, by linarith⟩) (by linarith) (Or.inr (by linarith))

end BridgePlan.Windows
