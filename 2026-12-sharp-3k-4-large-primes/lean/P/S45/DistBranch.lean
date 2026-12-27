import P.S45.DistChart
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# S45/DistBranch — the bridge from chart points to `K̄`: the general theorem (statement)

`AlgBranchThm m₁ m₂ m₃` (**library, general**): for finitely many elements `f₁, …, f_k` of `K̄ = \\overline{ℂ(z,x)}`
and every nonempty open set `U` of points `(z, x) ∈ ℂ^{ZX}`, there are a nonempty open `V ⊆ U` and functions
`F₁, …, F_k` holomorphic on `V` ("branches") such that a polynomial relation `P(z, x, f) = 0` holds in `K̄` iff
`P(z, x, F(z,x)) = 0` at every point of `V`.

Proof (standard): a primitive element `θ` of `ℂ(z,x)(f)`; on a ball in `U` avoiding the zeros of the leading
coefficient and of the discriminant of its minimal polynomial, a holomorphic root `Θ` exists (implicit function
theorem, `HasStrictFDerivAt`); `f_i = r_i(θ)` with `r_i` rational over `ℂ(z,x)`; `F_i = r_i(Θ)` on a smaller ball
avoiding the denominators; `ℂ(z,x)(θ) → {functions on V}`, `g(θ) ↦ g(Θ)`, is an injective ring map (a nonzero
element has an inverse, so its image vanishes nowhere on a further shrinking — or: not identically zero on a
connected `V` by the identity theorem). References: Forster, *Lectures on Riemann surfaces*, §8 (one variable);
Gunning–Rossi, *Analytic functions of several complex variables*, I.B, III.B.

Consequence used in the application (provable from it, not done here): derivatives of branches are branches of
`Dx a f` (implicit differentiation of the minimal polynomial).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

/-- **the general bridge theorem** (algebraic-function branches on an open set) -/
def AlgBranchThm (m₁ m₂ m₃ : ℕ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → Kbar m₁ m₂ m₃) (U : Set (ZX m₁ m₂ m₃ → ℂ)), IsOpen U → U.Nonempty →
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∃ F : Fin k → (ZX m₁ m₂ m₃ → ℂ) → ℂ,
      (∀ i, DifferentiableOn ℂ (F i) V) ∧
      ∀ P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin k) ℂ,
        (∀ p ∈ V, MvPolynomial.eval (Sum.elim p fun i => F i p) P = 0) ↔
          MvPolynomial.aeval (Sum.elim (fun o => algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt o)) f)
            P = 0

end S45

end Circle
