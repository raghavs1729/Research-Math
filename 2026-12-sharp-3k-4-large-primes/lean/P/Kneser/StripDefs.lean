import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Definitions for the strip theorem (BLUEPRINT B1.5, finite/strip.md)

`ℝ × F` with `F` a finite abelian group; Lebesgue measure on each sheet, normalized counting
measure on `F` (`stripMass`).
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

/-- the sheet of `X ⊆ ℝ × F` over `f` -/
def stripSlice (X : Set (ℝ × F)) (f : F) : Set ℝ := {x | (x, f) ∈ X}

/-- Lebesgue measure times counting measure (not normalized) -/
def rawMass (X : Set (ℝ × F)) : ℝ := ∑ f, (volume (stripSlice X f)).toReal

/-- Lebesgue measure times normalized counting measure -/
def stripMass (X : Set (ℝ × F)) : ℝ := rawMass X / Fintype.card F

/-- every sheet is a finite union of closed intervals of positive length -/
def IsStripArcUnion (X : Set (ℝ × F)) : Prop :=
  ∀ f, ∃ (m : ℕ) (c ℓ : Fin m → ℝ), (∀ i, 0 < ℓ i) ∧ stripSlice X f = ⋃ i, Icc (c i) (c i + ℓ i)

/-- the occupied sheets -/
def stripSheets (X : Set (ℝ × F)) : Set F := {f | (stripSlice X f).Nonempty}

/-- horizontal span `max − min` of the projection to `ℝ` -/
def hspan (X : Set (ℝ × F)) : ℝ := sSup (Prod.fst '' X) - sInf (Prod.fst '' X)

end CirclePlan
