import P.Circle.QStatements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Circle/QUnitaryStatements — QUARTER Q2 (endpoint pair, algebraic part) and Q8 (J-contraction)

Q6 (one-list closure contains `SU`) is stated as
`CirclePlan.Poly.specialUnitaryGroup_subset_closure` (M12) and not repeated; Q3–Q5, Q7 stay inside the
named hypothesis `QuarterUnitaryRankBound` (analytic monodromy, compact Lie groups).

Q2 for one list `X` with `m` arcs and mass `a = Σ (e_v − b_v) ∈ (0, 1)`: `α_v = e^{2πi b_v}`,
`β_v = e^{2πi e_v}`, `λ_v = −∏_{v'} sin π(b_v − e_{v'}) / (sin πa ∏_{v'≠v} sin π(b_v − b_{v'}))`,
`U = diag α`, `p_v = √λ_v`, `V = U (I + (e^{2πia} − 1) p p*)`.
-/

open Matrix Polynomial

noncomputable section

namespace Circle

/-- `λ_v` -/
def lamQ {m : ℕ} (X : ArcList m) (v : Fin m) : ℝ :=
  -(∏ v', Real.sin (Real.pi * (X.b v - X.e v'))) /
    (Real.sin (Real.pi * X.mass) * ∏ v' ∈ Finset.univ.erase v, Real.sin (Real.pi * (X.b v - X.b v')))

def alphaQ {m : ℕ} (X : ArcList m) (v : Fin m) : ℂ := Complex.exp (2 * Real.pi * Complex.I * X.b v)
def betaQ {m : ℕ} (X : ArcList m) (v : Fin m) : ℂ := Complex.exp (2 * Real.pi * Complex.I * X.e v)

/-- `U` and `V = U R_p` -/
def Uq {m : ℕ} (X : ArcList m) : Matrix (Fin m) (Fin m) ℂ := diagonal (alphaQ X)
def Vq {m : ℕ} (X : ArcList m) : Matrix (Fin m) (Fin m) ℂ :=
  let p : Fin m → ℂ := fun v => (Real.sqrt (lamQ X v) : ℂ)
  Uq X * (1 + (Complex.exp (2 * Real.pi * Complex.I * X.mass) - 1) • vecMulVec p (star p))

/-- a trilinear array applied to three vectors over `ℂ` -/
def tri3 {m₁ m₂ m₃ : ℕ} (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (a b c : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, a i * b j * c k * τ i j k

end Circle
