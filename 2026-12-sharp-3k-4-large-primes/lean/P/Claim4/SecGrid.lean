import P.Claim4.SecUpper
import P.Circle.B2Statements

/-!
# The section bound in the grid block's language

`resDigs_eq_digits`: the digit residues used by the sections are `digits MM Q` (closed on `A, B`,
open on `C`). `secDim_le_grid`: for the inputs `x = inputsOf Q R (digits MM Q) c` of the grid block, the section
dimension is at most `2ν dim P + 4ν m₃` with `P = multipliers Q R (digits MM Q) x`, i.e. exactly the hypothesis
`hinj` of `upper_of_multipliers` (Interface.lean) for the `dimP` of `Circle.Grid.upper_of_separation`
, with `N = ν = 2^{n₀}` and `D = 4ν m₃`. Remaining hypotheses: `GridOK` (integral endpoints
at order `Q`, `b ≤ e`, the triple inequality, distinct digit residues), nonvanishing of `x_A` on `Ω` (grid fact (c),
generic), injectivity of restriction to `Ω` on `V_l` (grid fact (a), `Circle.Vspace_inj_on_Omega`).
-/

open Finset Module

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the digit residues of the sections are digit sets -/
theorem resDigs_eq_digits (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (l : Fin 3) :
    MM.T.resDigs Q l = digits MM Q l := by
  ext z
  simp only [Trio.resDigs, Trio.listDigs, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  fin_cases l <;>
  simp only [digits, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, listDigits, arcDigits, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
  constructor
  all_goals first
    | (rintro ⟨d, ⟨a, ha, hd⟩, rfl⟩
       rcases a with a | a | a <;> simp [listOf] at ha <;>
         exact ⟨a, by simp only [Trio.digs, Trio.digitsOfArc, Trio.closedConv, listOf, Trio.startOf,
           Trio.endOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
           Matrix.tail_cons, if_true, if_false, Bool.false_eq_true] at hd ⊢; exact Finset.mem_image_of_mem _ hd⟩)
    | (rintro ⟨i, hi⟩
       simp only [if_true, if_false, Bool.false_eq_true, Finset.mem_image] at hi
       obtain ⟨d, hd, rfl⟩ := hi
       first
         | exact ⟨d, ⟨Sum.inl i, rfl, by simpa [Trio.digs, Trio.digitsOfArc, Trio.closedConv, listOf,
             Trio.startOf, Trio.endOf] using hd⟩, rfl⟩
         | exact ⟨d, ⟨Sum.inr (Sum.inl i), rfl, by simpa [Trio.digs, Trio.digitsOfArc, Trio.closedConv,
             listOf, Trio.startOf, Trio.endOf] using hd⟩, rfl⟩
         | exact ⟨d, ⟨Sum.inr (Sum.inr i), rfl, by simpa [Trio.digs, Trio.digitsOfArc, Trio.closedConv,
             listOf, Trio.startOf, Trio.endOf] using hd⟩, rfl⟩)

/-- **the hypothesis `hinj` of `upper_of_multipliers` for the grid block's inputs** -/
theorem secDim_le_grid (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (ok : MM.T.GridOK Q) (R : ℕ)
    (c : (Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (digits MM Q l) R))) → ℂ)
    (hx0 : ∀ s ∈ Omega Q R, inputsOf Q R (digits MM Q) c 0 s ≠ 0)
    (hVinj : ∀ l (g : ZMod Q → ℂ), g ∈ Vspace Q (digits MM Q l) → (∀ s ∈ Omega Q R, g s = 0) → g = 0)
    (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    (MM.T.secDim Q n₀ lj (inputsOf Q R (digits MM Q) c) y : ℝ) ≤
      2 * (2 ^ n₀ : ℕ) * (finrank ℂ (multipliers Q R (digits MM Q) (inputsOf Q R (digits MM Q) c)) : ℝ) +
        4 * (2 ^ n₀ : ℕ) * m₃ := by
  have hd : MM.T.resDigs Q = digits MM Q := funext (resDigs_eq_digits MM Q)
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  have hx : ∀ l, inputsOf Q R (digits MM Q) c l ∈ Vspace Q (MM.T.resDigs Q l) := fun l => by
    rw [hd]
    exact (Submodule.mem_inf.1 (inputsOf Q R (digits MM Q) c l |> fun _ =>
      ((Module.finBasis ℂ (Wspace Q (digits MM Q l) R)).equivFun.symm (fun i => c ⟨l, i⟩)).2)).1
  have := MM.T.secDim_le Q ok h₁ h₂ h₃ R n₀ lj _ hx hx0 y (by rw [hd]; exact hVinj)
  rw [hd] at this
  exact this

end Circle
