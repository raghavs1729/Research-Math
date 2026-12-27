import P.Grid.Claim2

/-!
# Grid/TwoSevenths — `a ≤ 2/7` from claims (2) and (3) (PROOF.md l.155–157; B2.15)

Claims (2) and (3) bound the same space `P`, so they must be used with the **same** `L` (hence the
same `R`) and at one common generic input. `claim2`/`claim3` each assert `∃ q₀ L`, which
does not give a common `L`; moreover `Admissible 0 Q` is never true, so an `∃ q₀` statement is
vacuous unless `q₀ > 0`. `Claim3Large` is claim (3) in the form needed: for every large `L`, with a
positive `q₀`. `claim2_L` (proved) gives claim (2) for every `L ≥ 2M`.
-/

open Module MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- claim (3) for every large `L`, with a positive denominator -/
def Claim3Large (MM : MatchedMinimum m₁ m₂ m₃) : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ (q₀ : ℕ) (C : ℝ), 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
    let R := ⌊MM.T.A.mass * Q⌋₊ - L
    Generically (fun c =>
      2 * (finrank ℂ (multipliers Q R (digits MM Q) (inputsOf Q R (digits MM Q) c)) : ℝ) ≤ R + C)

theorem exists_eval_ne_zero {σ : Type*} (p : MvPolynomial σ ℂ) (hp : p ≠ 0) :
    ∃ x, eval x p ≠ 0 := by
  by_contra h
  push_neg at h
  exact hp (MvPolynomial.funext fun x => by simp [h x])

theorem generically_exists {σ : Type*} {P : (σ → ℂ) → Prop} (h : Generically P) : ∃ x, P x := by
  obtain ⟨p, hp, hP⟩ := h
  obtain ⟨x, hx⟩ := exists_eval_ne_zero p hp
  exact ⟨x, hP x hx⟩

/-- **B2.15 consequence**: claim (3) for large `L` forces `a ≤ 2/7` -/
theorem mass_le_two_sevenths_of (MM : MatchedMinimum m₁ m₂ m₃) (h3 : Claim3Large MM) :
    MM.T.A.mass ≤ 2 / 7 := by
  set M := m₁ + m₂ + m₃
  set a := MM.T.A.mass
  obtain ⟨L₀, h3⟩ := h3
  set L := max L₀ (2 * M)
  obtain ⟨q₀, C', hq₀, h3'⟩ := h3 L (le_max_left _ _)
  have h2 := claim2_L MM L (le_max_right _ _)
  by_contra hlt
  push_neg at hlt
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ((M : ℝ) + 1 + L) + C') / (7 * a - 2))
  set Q := 12 * (M + 1) * q₀ * (N + 1)
  have hQpos : 0 < Q := by positivity
  haveI : NeZero Q := ⟨hQpos.ne'⟩
  have ad2 : Admissible (12 * (M + 1)) Q := ⟨hQpos, ⟨q₀ * (N + 1), by ring⟩⟩
  have ad3 : Admissible q₀ Q := ⟨hQpos, ⟨12 * (M + 1) * (N + 1), by ring⟩⟩
  obtain ⟨c, hc2, hc3⟩ := generically_exists ((h2 Q ad2).and (h3' Q ad3))
  have hRle : ((⌊MM.T.A.mass * Q⌋₊ - L : ℕ) : ℝ) ≤ a * Q := by
    have h0 : 0 ≤ a * Q := by have := MM.quarter_lt; positivity
    exact (Nat.cast_le.2 (Nat.sub_le _ _)).trans (Nat.floor_le h0)
  have hQN : (N : ℝ) < Q := by
    have : N < Q := by
      have : N + 1 ≤ Q := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    exact_mod_cast this
  have h7 : 0 < 7 * a - 2 := by linarith
  have hkey : (7 * a - 2) * Q ≤ 2 * ((M : ℝ) + 1 + L) + C' := by
    have e2 := hc2
    have e3 := hc3
    push_cast at e2
    nlinarith
  rw [div_lt_iff₀ h7] at hN
  nlinarith

end Circle.Grid
