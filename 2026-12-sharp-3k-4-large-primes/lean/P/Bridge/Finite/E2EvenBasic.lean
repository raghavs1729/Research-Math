import P.Bridge.Finite.E2Refl

/-!
# Lemma E2, Step 4 (`q` even): normalized facts

After the reflection if necessary, `2α = q + m`: then `β = α − m/2 = q/2` is the fixed point outside
`Λ`, reflection holds off `{α, β}`, and hole outputs lie in `Λ ∪ {β}`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E2P

variable {m α q : ℤ} {W : Finset ℤ} (h : E2P m α q W)
include h

/-- Normalized even data. -/
theorem even_data (hev : q % 2 = 0) (hαq : 2 * α = q + m) :
    q = 2 * (α - m / 2) ∧ 1 ≤ α - m / 2 ∧ α - m / 2 ∉ W ∧
      (∀ s, s % m ≠ α → s % m ≠ α - m / 2 → (inR W m s ↔ ¬ inR W m (q - s))) := by
  have hm := h.hm; have hevm := h.even; have hq1 := h.q1; have hα2 := h.α2
  obtain ⟨-, hβ, hrefl⟩ := h.refl_even hev
  have e : (α + m / 2) % m = α - m / 2 := by
    rw [show α + m / 2 = (α - m / 2) + 1 * m by omega, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · unfold inR at hβ; rwa [e] at hβ
  · intro s h1 h2; exact hrefl s h1 (by rw [e]; exact h2)

/-- Hole outputs lie in `Λ ∪ {β}`. -/
theorem even_out (hev : q % 2 = 0) (hαq : 2 * α = q + m) {H w : ℤ} (hH : H ∉ W.erase α + W)
    (hw : w ∈ W) (h0 : 0 ≤ H - w) (h1 : H - w ≤ m - 1) :
    inR W m (q - H + w) ∨ (q - H + w) % m = α - m / 2 := by
  have hm := h.hm; have hevm := h.even
  obtain ⟨hq, hβ1, hβW, hrefl⟩ := h.even_data hev hαq
  obtain ⟨r1, -⟩ := h.hole_rule hH hw
  rcases r1 with r1 | r1
  · by_cases hb : H - w = α - m / 2
    · right
      rw [show q - H + w = α - m / 2 by omega, Int.emod_eq_of_lt (by omega) (by omega)]
    · left
      have hα : H - w ≠ α := fun e => r1 (e ▸ h.αW)
      have := (hrefl (H - w) (by rw [Int.emod_eq_of_lt h0 (by omega)]; exact hα)
        (by rw [Int.emod_eq_of_lt h0 (by omega)]; exact hb)).not.1
        (by rwa [inR_lt h0 (by omega)])
      push Not at this
      rwa [show q - (H - w) = q - H + w by ring] at this
  · left
    rw [show q - H + w = α - m + 1 * 0 by omega]
    rw [inR_neg (by have := h.α1; omega) (by have := h.α2; omega), show α - m + 1 * 0 + m = α by ring]
    exact h.αW

/-- Reflection on `[0, q]` off `β` (for `α > q`). -/
theorem srefl_even (hev : q % 2 = 0) (hαq : 2 * α = q + m) {s : ℤ} (h0 : 0 ≤ s) (hs : s ≤ q)
    (hsβ : s ≠ α - m / 2) : s ∈ W ↔ q - s ∉ W := by
  have hm := h.hm; have hq2 := h.q2; have hevm := h.even
  obtain ⟨hq, hβ1, hβW, hrefl⟩ := h.even_data hev hαq
  have := hrefl s (by rw [Int.emod_eq_of_lt h0 (by omega)]; omega)
    (by rw [Int.emod_eq_of_lt h0 (by omega)]; exact hsβ)
  rwa [inR_lt h0 (by omega), inR_lt (by omega) (by omega)] at this

end E2P

end BridgePlan.Finite
