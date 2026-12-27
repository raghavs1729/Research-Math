import P.QC.QIntDegDefs

/-!
# QC/QIntDegDefs2 — the core inequality of `lem:w3-degU` (frozen statement `DegCore`)

Abstract form over `Lp = ℂ(P)[T,T⁻¹]`, `F = FT`, `A = FT̄`: Laurent families `w^U` (`r`), `w^H` (`r + c`, independent
over `F`), vectors `y` (`c`) in the `F`-span of `w^H`, `A`-valued `F`-linear forms `Λ_i` killing `w^U`, with
`det Λ_i(y_j) ≠ 0`, and integral at every place (trivial on `ℂ(P)`) on the sections of the span of `w^H` that are
integral in the frame `B, E` (this is `lem:w3-integral`). If the Plücker coordinates of `w^U` generate the unit ideal
and the degree of `w^H` (in the sense of `DegNonneg`) is `≥ 0`, then so is the degree of `w^U`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace Circle.QInt

open QC2

/-- **(D4)** the core inequality -/
def DegCore : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (B E : Idx m₁ m₂ m₃ → ℤ), (∀ α, B α ≤ E α) → ∀ (r c : ℕ)
    (wU : Fin r → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃))
    (y : Fin c → Idx m₁ m₂ m₃ → FT m₁ m₂ m₃)
    (wH : Fin (r + c) → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃)),
    LinearIndependent (FT m₁ m₂ m₃)
      (fun j a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH j a)) →
    (∀ j, (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a)) ∈
      Submodule.span (FT m₁ m₂ m₃)
        (Set.range fun j a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH j a))) →
    (∀ j, y j ∈ Submodule.span (FT m₁ m₂ m₃)
        (Set.range fun j a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH j a))) →
    ∀ Lam : Fin c → (Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) →ₗ[FT m₁ m₂ m₃] AlgebraicClosure (FT m₁ m₂ m₃),
    (∀ i j, Lam i (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a)) = 0) →
    (Matrix.of fun i j => Lam i (y j)).det ≠ 0 →
    (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ),
      (∀ k : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _ (cF k)) ≤ 1) →
      ∀ h ∈ Submodule.span (FT m₁ m₂ m₃)
        (Set.range fun j a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH j a)),
      (∀ α, v (algebraMap (FT m₁ m₂ m₃) _ (h α)) ≤
        max (v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ B α) (v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ E α)) →
      ∀ i, v (Lam i h) ≤ 1) →
    (∃ lam : {I : Finset (Idx m₁ m₂ m₃) // I.card = r} → LaurentPolynomial (Fp m₁ m₂ m₃),
      ∑ I, lam I * plucker wU I = 1) →
    (∀ J J', plucker wH J ≠ 0 → plucker wH J' ≠ 0 →
      0 ≤ (ordZero (plucker wH J) - ∑ a ∈ J.1, B a) + (∑ a ∈ J'.1, E a - degTop (plucker wH J'))) →
    ∀ I I', plucker wU I ≠ 0 → plucker wU I' ≠ 0 →
      0 ≤ (ordZero (plucker wU I) - ∑ a ∈ I.1, B a) + (∑ a ∈ I'.1, E a - degTop (plucker wU I'))

end Circle.QInt
