import P.Claim4.GridFacts
import P.Claim4.Interface
import P.Grid.Claim3Final

/-!
# `upper` of claim (4) from claim (1)

The paper's upper bound for the sections (w1-second.tex, proof of Prop. bg, "Upper bound"; secondsections.md
l.214–228): `dim 𝒴 ≤ ν dim P + 2ν m₃ ≤ ½ ν R + O(1)`. Here, with `secDim = 2 dim 𝒴` and `ν = 2^{n₀}`:

`upper_of_claim1' MM hc1`: for every large band `L` there are `q > 0` and `C` such that at every order `Q` divisible
by `q`, `GridOK` holds and, for generic inputs `x`, **for every choice of pairs and directions**,
`secDim ≤ ν Q a + ν C`.

Ingredients: the injection of sections into `P^{2ν}` (`secDim_le_generic`, GridFacts.lean, grid hypotheses
discharged) and claim (3) of the grid block in the form `Circle.Grid.upper_of_claim1` (
`Grid/Claim3Final.lean`), whose only hypothesis `hc1` is the conclusion of claim (1)
(`Circle.claim1 hU MM`). The orders are the common multiples of the grid's `q₀`, of `12(M+1)` and of the common
denominator of `exists_gridOK`.
-/

open Finset Module MvPolynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- genericity is preserved by adding variables (through an injective change of index) -/
theorem Generically.comp {σ τ : Type*} {P : (σ → ℂ) → Prop} (h : Generically P) (f : σ → τ)
    (hf : Function.Injective f) : Generically (fun c : τ → ℂ => P (c ∘ f)) := by
  obtain ⟨p, hp, hP⟩ := h
  refine ⟨rename f p, fun h0 => hp ?_, fun c hc => hP _ ?_⟩
  · exact rename_injective f hf (by rw [h0, map_zero])
  · rwa [eval_rename] at hc

/-- **`upper` from claim (1)** (with all grid hypotheses discharged) -/
theorem upper_of_claim1' (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ (q : ℕ) (C : ℝ), 0 < q ∧ ∀ Q, ∀ [NeZero Q], q ∣ Q →
      MM.T.GridOK Q ∧
      Generically (fun c => ∀ (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ),
        (MM.T.secDim Q n₀ lj (inputsOf Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) c) y : ℝ) ≤
          (2 ^ n₀ : ℕ) * Q * MM.T.A.mass + (2 ^ n₀ : ℕ) * C) := by
  obtain ⟨L₀, hL₀⟩ := Grid.upper_of_claim1 MM hc1
  obtain ⟨D, hD, hok⟩ := exists_gridOK MM
  refine ⟨max L₀ (2 * (m₁ + m₂ + m₃)), fun L hL => ?_⟩
  obtain ⟨q₀, C, hq₀, hgrid⟩ := hL₀ L (le_of_max_le_left hL)
  have hL2 : 2 * (m₁ + m₂ + m₃) ≤ L := le_of_max_le_right hL
  set q₁ := 12 * (m₁ + m₂ + m₃ + 1)
  refine ⟨q₀ * q₁ * D, C + 4 * m₃, by positivity, fun Q _ hQ => ?_⟩
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have h₀ : q₀ ∣ Q := dvd_trans (dvd_trans (dvd_mul_right q₀ q₁) (dvd_mul_right _ D)) hQ
  have h₁ : q₁ ∣ Q := dvd_trans (dvd_trans (dvd_mul_left q₁ q₀) (dvd_mul_right _ D)) hQ
  have h₂ : D ∣ Q := dvd_trans (dvd_mul_left D _) hQ
  have ok := hok Q h₂
  refine ⟨ok, ?_⟩
  refine ((hgrid Q ⟨hQpos, h₀⟩).and (secDim_le_generic MM L hL2 Q ⟨hQpos, h₁⟩ ok)).mono
    fun c hc n₀ lj y => ?_
  have := hc.1 (2 ^ n₀) _ (4 * (2 ^ n₀ : ℕ) * m₃) (hc.2 n₀ lj y)
  calc (MM.T.secDim Q n₀ lj (inputsOf Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) c) y : ℝ)
      ≤ ((2 ^ n₀ : ℕ) : ℝ) * Q * MM.T.A.mass + (((2 ^ n₀ : ℕ) : ℝ) * C + 4 * (2 ^ n₀ : ℕ) * m₃) := this
    _ = (2 ^ n₀ : ℕ) * Q * MM.T.A.mass + (2 ^ n₀ : ℕ) * (C + 4 * m₃) := by ring

end Circle
