import Mathlib
import P.QD.QSectAlg

/-!
# QD/QSectAlg2 — two more frozen algebra statements, Mathlib only

* `KerBaseChangeStmt` (KBC): the kernel of finitely many linear forms commutes with extension of scalars.
* `BridgeCoreStmt`: for an invertible matrix `G₀` over `ℂ[T,T⁻¹]` there is a field homomorphism
  `ℂ(T,x) → ℂ(p)(T)` with `T ↦ T`, `x_a ↦ Σ_{a'} p_{a'} G₀(a',a)` (`x = G₀ᵗ p`).
-/

open Polynomial LaurentPolynomial

noncomputable section

namespace Circle.QSect

/-- **KBC** -/
def KerBaseChangeStmt : Prop :=
  ∀ (K F : Type) [Field K] [Field F] (ψ : K →+* F) (ι : Type) [Fintype ι] [DecidableEq ι]
    (t : ℕ) (n : Fin t → ι → K) (y : ι → F), (∀ i, ∑ a, ψ (n i a) * y a = 0) →
    y ∈ Submodule.span F ((fun (h : ι → K) a => ψ (h a)) '' {h : ι → K | ∀ i, ∑ a, n i a * h a = 0})

/-- **bridge, abstract core** -/
def BridgeCoreStmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (j : ℂ[T;T⁻¹] →+* (FractionRing (MvPolynomial ι ℂ))[T;T⁻¹]),
    (∀ c : ℂ, j (LaurentPolynomial.C c) = LaurentPolynomial.C (algebraMap ℂ _ c)) →
    (∀ n : ℤ, j (LaurentPolynomial.T n) = LaurentPolynomial.T n) →
    ∀ G₀ : Matrix ι ι ℂ[T;T⁻¹], G₀.det ≠ 0 →
    ∃ θ : FractionRing (MvPolynomial (Option ι) ℂ) →+*
        FractionRing ((FractionRing (MvPolynomial ι ℂ))[T;T⁻¹]),
      θ (algebraMap (MvPolynomial (Option ι) ℂ) _ (MvPolynomial.X none)) =
        algebraMap ((FractionRing (MvPolynomial ι ℂ))[T;T⁻¹]) _ (LaurentPolynomial.T 1) ∧
      ∀ a, θ (algebraMap (MvPolynomial (Option ι) ℂ) _ (MvPolynomial.X (some a))) =
        algebraMap ((FractionRing (MvPolynomial ι ℂ))[T;T⁻¹]) _
          (∑ a', LaurentPolynomial.C (algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ))
            (MvPolynomial.X a')) * j (G₀ a' a))

end Circle.QSect
