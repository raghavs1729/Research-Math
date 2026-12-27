import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Circle/Generic — "generic", generic rank, derivatives (MISSING M8)

## Conventions fixed here (UNCLEAR.md)

* **U8 ("generic").** A property `P` of points `x : σ → K` holds *generically* if it holds off the zero
  set of one nonzero polynomial: `Generically P := ∃ p ≠ 0, ∀ x, eval x p ≠ 0 → P x`. Finite
  conjunctions of generic properties are generic (`Generically.and`), which is the "finite intersection
  of dense open sets" of gradientoverlap.md l.96–98. Statements "over the function field" are
  statements about matrices over `GenField σ K := FractionRing (MvPolynomial σ K)`, evaluated at the
  generic point `genPt` (the variables). Differentiation of rational sections is done with
  `MvPolynomial.pderiv` on numerators and denominators (no analytic charts); the analytic charts of
  §3 are handled by a transfer lemma still to be stated (UNCLEAR U18).
* **U9 (uniformity in `Q`).** Every asymptotic statement is written
  `∃ C, ∀ Q, (admissible Q) → ∀ x, (x in the generic set for Q) → |…| ≤ C`, with `C` chosen before `Q`
  and the generic set allowed to depend on `Q`. The helper `EventuallyBounded` records this shape.
-/

noncomputable section

namespace Circle

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- the field of rational functions in the variables `σ` -/
abbrev GenField (σ K : Type*) [Field K] := FractionRing (MvPolynomial σ K)

/-- the generic point: the vector of variables -/
def genPt : σ → GenField σ K := fun i => algebraMap (MvPolynomial σ K) _ (X i)

/-- **U8.** `P` holds off a proper hypersurface -/
def Generically (P : (σ → K) → Prop) : Prop :=
  ∃ p : MvPolynomial σ K, p ≠ 0 ∧ ∀ x, eval x p ≠ 0 → P x

theorem Generically.and {P P' : (σ → K) → Prop} (h : Generically P) (h' : Generically P') :
    Generically (fun x => P x ∧ P' x) := by
  obtain ⟨p, hp, hP⟩ := h
  obtain ⟨q, hq, hQ⟩ := h'
  exact ⟨p * q, mul_ne_zero hp hq, fun x hx => by
    rw [eval_mul] at hx
    exact ⟨hP x (left_ne_zero_of_mul hx), hQ x (right_ne_zero_of_mul hx)⟩⟩

theorem Generically.mono {P P' : (σ → K) → Prop} (h : Generically P) (hPP : ∀ x, P x → P' x) :
    Generically P' := by
  obtain ⟨p, hp, hP⟩ := h
  exact ⟨p, hp, fun x hx => hPP x (hP x hx)⟩

/-- generic rank of a polynomial matrix: its rank over the function field -/
def genRank {ι κ : Type*} [Fintype κ] (M : Matrix ι κ (MvPolynomial σ K)) : ℕ :=
  (M.map (algebraMap (MvPolynomial σ K) (GenField σ K))).rank

/-- **U9.** the shape of every `O(1)` statement along a family of grids -/
def EventuallyBounded (admissible : ℕ → Prop) (generic : ℕ → Prop) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ Q, admissible Q → generic Q → |f Q| ≤ C

end Circle
