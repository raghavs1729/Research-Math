import P.Claim4.GridOKProof
import P.Grid.Claim2
import P.Grid.Inj

/-!
# The grid hypotheses of the section bound, discharged

`secDim_le_grid` (SecGrid.lean) has three hypotheses besides the order: `GridOK` (GridOKProof.lean), nonvanishing of
the input `x_A` on `Ω` (`hx0`) and injectivity of restriction to `Ω` on each `V_l` (`hVinj`). Here, for the grid
block's constants (`M = m₁+m₂+m₃`, every band `L ≥ 2M`, orders `Q` divisible by `12(M+1)`; those of
`Circle.Grid.claim2_L`, `Grid/Claim2.lean`):
* `R + |𝔇_l| ≤ Q` for each list (`digits_small`), hence `hVinj` from `Circle.Grid.Vspace_inj_on_Omega`
  (grid block, `Grid/Inj.lean`);
* `hx0` holds generically (`Circle.Grid.generic_ne_zero` with `Circle.Grid.exists_Wspace_ne_zero`);
* hence (`secDim_le_generic`): for every admissible order `Q` (multiple of `12(M+1)` and of the common denominator
  `D` of `exists_gridOK`) and **generic** inputs, for all directions, `secDim ≤ 2ν dim P + 4ν m₃`. This is the
  hypothesis `hinj` of `upper_of_multipliers` (Interface.lean).
The arithmetic repeats the first lines of the grid block's proof of `claim2_L` (they are local `have`s there).
-/

open Finset Module

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the band `R = ⌊aQ⌋ − L` is small against the digit counts: `R < Q`, `R + |𝔇_l| ≤ Q`, and `R` is at most the
number of consecutive digit pairs of `A` -/
theorem digits_small (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) (hL : 2 * (m₁ + m₂ + m₃) ≤ L)
    (Q : ℕ) [NeZero Q] (hadm : Admissible (12 * (m₁ + m₂ + m₃ + 1)) Q) :
    let R := ⌊MM.T.A.mass * Q⌋₊ - L
    R < Q ∧ (∀ l, R + (digits MM Q l).card ≤ Q) ∧ R ≤ (Grid.runDigits Q MM.T.A true 1).card := by
  set M := m₁ + m₂ + m₃
  intro R
  have hRdef : R = ⌊MM.T.A.mass * Q⌋₊ - L := rfl
  have hLr : (2 * M : ℝ) ≤ L := by exact_mod_cast hL
  set a := MM.T.A.mass with ha
  set X0 := digits MM Q
  have hQ : 12 * (M + 1) ≤ Q := Nat.le_of_dvd hadm.1 hadm.2
  have hQr : (12 * (M + 1) : ℝ) ≤ Q := by exact_mod_cast hQ
  have ha1 : 1 / 4 < a := MM.quarter_lt
  have ha2 : a ≤ 1 / 3 := MM.le_third
  have hB : MM.T.B.mass = a := MM.balanced.1.symm
  have hC : MM.T.C.mass = a := MM.balanced.2.symm.trans MM.balanced.1.symm
  have hm₁ : (m₁ : ℝ) ≤ M := by exact_mod_cast (show m₁ ≤ M by omega)
  have hm₂ : (m₂ : ℝ) ≤ M := by exact_mod_cast (show m₂ ≤ M by omega)
  have hm₃ : (m₃ : ℝ) ≤ M := by exact_mod_cast (show m₃ ≤ M by omega)
  have hX0 : X0 0 = listDigits Q MM.T.A true := rfl
  have hX1 : X0 1 = listDigits Q MM.T.B true := rfl
  have hX2 : X0 2 = listDigits Q MM.T.C false := rfl
  have c0u := Grid.card_listDigits_le Q MM.T.A true
  have c1u := Grid.card_listDigits_le Q MM.T.B true
  have c2u := Grid.card_listDigits_le Q MM.T.C false
  rw [hB] at c1u
  rw [hC] at c2u
  have haQ : 0 ≤ a * Q := by positivity
  have hfl1 : (⌊a * Q⌋₊ : ℝ) ≤ a * Q := Nat.floor_le haQ
  have hRle : (R : ℝ) ≤ a * Q := by
    have : R ≤ ⌊a * Q⌋₊ := by omega
    exact (Nat.cast_le.2 this).trans hfl1
  have hRQ : R < Q := by
    have : (R : ℝ) < Q := by nlinarith
    exact_mod_cast this
  refine ⟨hRQ, ?_, ?_⟩
  · intro l
    have key : ∀ c : ℕ, (c : ℝ) ≤ Q * a + M → R + c ≤ Q := by
      intro c hc
      have : (R : ℝ) + c ≤ Q := by nlinarith
      exact_mod_cast this
    fin_cases l
    · exact key _ (by simp only [Fin.zero_eta, Fin.isValue]; rw [hX0]; linarith)
    · exact key _ (by simp only [Fin.mk_one, Fin.isValue]; rw [hX1]; linarith)
    · exact key _ (by simp only [Fin.reduceFinMk, Fin.isValue]; rw [hX2]; linarith)
  · have hc := Grid.card_runDigits_ge Q MM.T.A true 1
    rcases le_or_gt ⌊a * Q⌋₊ L with h | h
    · have : R = 0 := by omega
      omega
    · have : (R : ℝ) = ⌊a * Q⌋₊ - L := by
        rw [hRdef]; push_cast [h.le]; ring
      have : (R : ℝ) ≤ (Grid.runDigits Q MM.T.A true 1).card := by
        push_cast at hc; nlinarith
      exact_mod_cast this

/-- **grid fact (c), generic**: `x_A ≠ 0` on `Ω` for generic inputs -/
theorem generic_hx0 (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) (hL : 2 * (m₁ + m₂ + m₃) ≤ L)
    (Q : ℕ) [NeZero Q] (hadm : Admissible (12 * (m₁ + m₂ + m₃ + 1)) Q) :
    let R := ⌊MM.T.A.mass * Q⌋₊ - L
    Generically (fun c => ∀ s ∈ Omega Q R, inputsOf Q R (digits MM Q) c 0 s ≠ 0) := by
  intro R
  obtain ⟨hRQ, hsmall, hDcard⟩ := digits_small MM L hL Q hadm
  have hD := Grid.runDigits_mem Q MM.T.A true
  have hne : (digits MM Q 0).Nonempty := by
    rcases Nat.eq_zero_or_pos R with h0 | hpos
    · -- `R = 0`: still the digit set of `A` is nonempty (it has at least `Qa − m₁ > 0` elements)
      have c0l := Grid.card_listDigits_ge Q MM.T.A true
      have hQ : 12 * (m₁ + m₂ + m₃ + 1) ≤ Q := Nat.le_of_dvd hadm.1 hadm.2
      have hQr : (12 * (m₁ + m₂ + m₃ + 1) : ℝ) ≤ Q := by exact_mod_cast hQ
      have ha1 : 1 / 4 < MM.T.A.mass := MM.quarter_lt
      rw [← Finset.card_pos]
      have : (0 : ℝ) < (digits MM Q 0).card := by
        show (0 : ℝ) < (listDigits Q MM.T.A true).card
        have : (0 : ℝ) ≤ m₂ + m₃ := by positivity
        nlinarith
      exact_mod_cast this
    · obtain ⟨d, hd⟩ := Finset.card_pos.1 (lt_of_lt_of_le hpos hDcard)
      exact ⟨d, (hD d hd).1⟩
  have hgood : ∀ n ∈ Omega Q R, ∃ w ∈ Wspace Q (digits MM Q 0) R, w n ≠ 0 := fun n hn =>
    Grid.exists_Wspace_ne_zero Q R (digits MM Q 0) _ hne hD hDcard hRQ n hn
  exact Grid.generic_ne_zero Q R (digits MM Q) hgood

/-- **the section bound for generic grid inputs** (hypothesis `hinj` of `upper_of_multipliers`) -/
theorem secDim_le_generic (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) (hL : 2 * (m₁ + m₂ + m₃) ≤ L)
    (Q : ℕ) [NeZero Q] (hadm : Admissible (12 * (m₁ + m₂ + m₃ + 1)) Q) (ok : MM.T.GridOK Q) :
    let R := ⌊MM.T.A.mass * Q⌋₊ - L
    Generically (fun c => ∀ (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ),
      (MM.T.secDim Q n₀ lj (inputsOf Q R (digits MM Q) c) y : ℝ) ≤
        2 * (2 ^ n₀ : ℕ) * (finrank ℂ (multipliers Q R (digits MM Q) (inputsOf Q R (digits MM Q) c)) : ℝ) +
          4 * (2 ^ n₀ : ℕ) * m₃) := by
  intro R
  obtain ⟨-, hsmall, -⟩ := digits_small MM L hL Q hadm
  refine (generic_hx0 MM L hL Q hadm).mono fun c hc n₀ lj y => ?_
  refine secDim_le_grid MM Q ok R c hc (fun l g hg h0 => ?_) n₀ lj y
  exact Grid.Vspace_inj_on_Omega Q R (digits MM Q l) (by have := hsmall l; omega) g hg h0

end Circle
