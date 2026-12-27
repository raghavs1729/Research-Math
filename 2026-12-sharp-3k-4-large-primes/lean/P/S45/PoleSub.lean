import Mathlib.RingTheory.Valuation.Basic

/-!
# S45/PoleSub — the polar index of a field whose own residue may vanish (item 4 of the `PolarPairVal0TN` plan)

At one valuation `w` with `w π < 1` (`π = T^Q − 1`), let `a i = λ_i(X)`, `b i = λ_i(Y₀)` (linear eigenvalue
functionals, indices restricted by `P`). If `Y₀` and two combinations `X + t₁ Y₀`, `X + t₂ Y₀` (`w t₁, w t₂ ≤ 1`,
`w (t₂ − t₁) = 1`) each have exactly one simple pole (`w(λ) w(π) = 1`) and are integral at the other indices, then
the pole of `X + t₁ Y₀` sits at the polar index of `Y₀`, and `X` is integral at every other index. This is the
subtraction step of the paper (`lem:w2-polar` (b) applied to `Y₀` and to `Y + t Y₀`, w2-a6.tex l.856–860), used at
centres where the residue `g` of `X` itself may vanish.
-/

namespace Circle

namespace S45

namespace Sep

/-- a simple pole is not integral -/
theorem not_le_one_of_pole {Ω : Type*} [Field Ω] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation Ω Γ) {a π : Ω} (hπ : w π < 1) (hp : w a * w π = 1) : 1 < w a := by
  by_contra h
  have := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (not_lt.1 h) hπ zero_le zero_lt_one
  rw [hp, one_mul] at this
  exact lt_irrefl _ this

/-- **subtraction of the polar link** (see the header) -/
theorem sub_polar_index {Ω : Type*} [Field Ω] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation Ω Γ) {ι : Type*} (P : ι → Prop) (a b : ι → Ω) (π t₁ t₂ : Ω) (hπ : w π < 1)
    (ht₁ : w t₁ ≤ 1) (ht₁₂ : w (t₂ - t₁) = 1)
    {i : ι} (hi : P i) (hYp : w (b i) * w π = 1) (hYo : ∀ i', i' ≠ i → P i' → w (b i') ≤ 1)
    {j₁ : ι} (hj₁ : P j₁) (h1p : w (a j₁ + t₁ * b j₁) * w π = 1)
    (h1o : ∀ i', i' ≠ j₁ → P i' → w (a i' + t₁ * b i') ≤ 1)
    {j₂ : ι} (h2o : ∀ i', i' ≠ j₂ → P i' → w (a i' + t₂ * b i') ≤ 1) :
    j₁ = i ∧ ∀ i', i' ≠ i → P i' → w (a i') ≤ 1 := by
  have hj : j₁ = i := by
    by_contra hne
    have hbi := not_le_one_of_pole w hπ hYp
    have hai := h1o i (Ne.symm hne) hi
    have ha1 := not_le_one_of_pole w hπ h1p
    have hb1 := hYo j₁ hne hj₁
    -- `X + t₂ Y₀` has a pole at `i` and at `j₁`
    have e : ∀ k, a k + t₂ * b k = (a k + t₁ * b k) + (t₂ - t₁) * b k := fun k => by ring
    have pi : 1 < w (a i + t₂ * b i) := by
      rw [e]
      have h2 : w ((t₂ - t₁) * b i) = w (b i) := by rw [map_mul, ht₁₂, one_mul]
      rw [add_comm, Valuation.map_add_eq_of_lt_left] <;> rw [h2]
      · exact hbi
      · exact lt_of_le_of_lt hai hbi
    have pj : 1 < w (a j₁ + t₂ * b j₁) := by
      rw [e]
      have h2 : w ((t₂ - t₁) * b j₁) ≤ 1 := by rw [map_mul, ht₁₂, one_mul]; exact hb1
      rw [Valuation.map_add_eq_of_lt_left]
      · exact ha1
      · exact lt_of_le_of_lt h2 ha1
    by_cases hi2 : i = j₂
    · subst hi2
      exact absurd (h2o j₁ hne hj₁) (not_le.2 pj)
    · exact absurd (h2o i hi2 hi) (not_le.2 pi)
  refine ⟨hj, fun i' hne hP => ?_⟩
  have e : a i' = (a i' + t₁ * b i') - t₁ * b i' := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (h1o i' (hj ▸ hne) hP) ?_)
  rw [map_mul]
  exact mul_le_one ht₁ (hYo i' hne hP)

end Sep

end S45

end Circle
