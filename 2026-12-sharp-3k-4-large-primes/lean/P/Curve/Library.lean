import P.Curve.Places

/-!
# Outside library facts used by sections 3 and 4: exact statements

Each `def … : Prop` below is the minimal form of one library fact that the §3 block (
B3.8–B3.18) or the §4 blocks (`the cover argument`, `the cover argument`, B4.5–B4.15) carry as an unproved input.
None of these is assumed anywhere in `P/Curve`; they are statements only.
-/

open MvPolynomial IntermediateField

namespace CirclePlan.Curve

universe u

/-- **L1 (C14, B4.13): places of a function field of one variable over `ℂ`.** Every field finite over
`ℂ(z)`, `z` transcendental, carries places with the fundamental equality (`FunctionFieldPlaces`), hence the
curve hypothesis of B4.13 (`FunctionFieldPlaces.toCurve`). -/
def FundamentalEquality : Prop :=
  ∀ (F : Type u) [Field F] [Algebra ℂ F] (z : F), Transcendental ℂ z → FiniteDimensional ℂ⟮z⟯ F →
    ∃ Pt : Type u, Nonempty (FunctionFieldPlaces F Pt)

/-- **L2 (C3 (a), C17; B3.8): the polynomials vanishing on a holomorphic image of a connected open set form
a prime ideal.** -/
def VanishingIdealPrime : Prop :=
  ∀ (k : ℕ) (σ : Type) [Fintype σ] (U : Set (Fin k → ℂ)) (φ : (Fin k → ℂ) → σ → ℂ),
    IsOpen U → IsPreconnected U → U.Nonempty → DifferentiableOn ℂ φ U →
    (vanishingIdeal ℂ (φ '' U) : Ideal (MvPolynomial σ ℂ)).IsPrime

/-- **L3 (C3 (b), C4, C16; B3.8): the Zariski closure of a holomorphic image has dimension at least the
generic rank** — the vanishing ideal has height `≤ card σ − r`, `r` the generic rank of the derivative.
(Equality is false for transcendental maps: `t ↦ (t, eᵗ)` has rank `1` and vanishing ideal `0`. The reverse
inequality comes from an algebraic set of dimension `r` containing the image, supplied by the geometry: the
focal graph lies in the rank locus.) With L2 and mathlib's `UniqueFactorizationMonoid.isPrincipal_of_height_eq_one`
(height-one primes of a UFD are principal; M9), height exactly `1` gives one irreducible equation. -/
def GermHeight : Prop :=
  ∀ (k : ℕ) (σ : Type) [Fintype σ] (U : Set (Fin k → ℂ)) (φ : (Fin k → ℂ) → σ → ℂ) (r : ℕ),
    IsOpen U → IsPreconnected U → DifferentiableOn ℂ φ U →
    (∃ x ∈ U, Module.finrank ℂ (LinearMap.range (fderiv ℂ φ x : (Fin k → ℂ) →ₗ[ℂ] σ → ℂ)) = r) →
    (∀ x ∈ U, Module.finrank ℂ (LinearMap.range (fderiv ℂ φ x : (Fin k → ℂ) →ₗ[ℂ] σ → ℂ)) ≤ r) →
    (vanishingIdeal ℂ (φ '' U) : Ideal (MvPolynomial σ ℂ)).height ≤ (Fintype.card σ - r : ℕ)

/-- **L4 (C6; `PdExt` of B4.3–B4.12): derivations extend along algebraic extensions in characteristic `0`.**
With `Derivation.extendFrac` (`P/Poly/FracDerivation`) this gives `Dx` with `PdExt Dx` on
`K̄ = AlgebraicClosure ℂ(z,x)`. -/
def DerivationExtension : Prop :=
  ∀ (k K L : Type u) [Field k] [Field K] [Field L] [CharZero K] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [Algebra.IsAlgebraic K L] (D : Derivation k K K),
    ∃ D' : Derivation k L L, ∀ x : K, D' (algebraMap K L x) = algebraMap K L (D x)

/-- **L5 (cyclic descent, fielddescent.md l.250–256; also `G` rational): Galois descent of subspaces.**
A subspace of `Lⁿ` stable under `Gal(L/K)` is spanned by its `K`-rational vectors. -/
def GaloisDescent : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (n : ℕ)
    (W : Submodule L (Fin n → L)), (∀ σ : L ≃ₐ[K] L, ∀ w ∈ W, (fun a => σ (w a)) ∈ W) →
    W = Submodule.span L {w | w ∈ W ∧ ∀ a, w a ∈ Set.range (algebraMap K L)}

/-- **L6 (C7; B3.11–B3.17 (U17), B4.13 §1, branchwidth, graphroots): Grothendieck's splitting theorem on
`P¹`, Birkhoff form.** Every invertible matrix over `ℂ[T, T⁻¹]` is `A · diag(Tᵃⁱ) · B` with `A` invertible
over `ℂ[T]` and `B` invertible over `ℂ[T⁻¹]`. -/
def BirkhoffFactorization : Prop :=
  ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) (LaurentPolynomial ℂ)), IsUnit g.det →
    ∃ (A B : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (a : Fin n → ℤ), IsUnit A.det ∧ IsUnit B.det ∧
      g = A.map Polynomial.toLaurent * Matrix.diagonal (fun i => LaurentPolynomial.T (a i)) *
        B.map (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ))

/-- **L7 (C5 (c); the cover argument "Next" 1 (c)): extensions of a valuation to the algebraic closure are conjugate**
(characteristic `0`, as for `K = ℂ(z,x)`). -/
def ValuationConjugacy : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (Γ : Type u) [LinearOrderedCommGroupWithZero Γ]
    (v w : Valuation (AlgebraicClosure K) Γ),
    (∀ x : K, v (algebraMap K _ x) = w (algebraMap K _ x)) →
    ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, (v.comap σ.toAlgHom.toRingHom).IsEquiv w

end CirclePlan.Curve
