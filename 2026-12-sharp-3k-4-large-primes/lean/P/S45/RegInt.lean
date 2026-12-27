import P.S45.PoleInertia
import P.S45.Transfer
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# S45/RegInt — integrality over `ℂ[z,x]` gives regularity at every extension of a `D`-adic order

The source's input for B4.5/B4.9 is that the eigenvalues `ℓ_s(Y)` of the polynomial Jacobian `J_Y` are
integral over `ℂ[z,x]`; `poleOrder_puiseux` asks `v(ℓ_s(Y)) ≤ 1` for every extension `v` (`hreg`).
`le_one_of_integral`: a root of a monic polynomial with coefficients in `ℂ[z,x]` has `v ≤ 1` for every
extension `v` of the `D`-adic order (`Transfer.le_one_of_monic`).
-/

open MvPolynomial Polynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- `ℂ[z,x] → K̄` as a ring hom -/
def polyBarHom : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* 𝕂 :=
  (algebraMap (Kzx m₁ m₂ m₃) 𝕂).comp (algebraMap _ (Kzx m₁ m₂ m₃))

theorem polyBarHom_apply (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : polyBarHom r = polyBar r := rfl

/-- **integral over `ℂ[z,x]` ⇒ regular at every extension of the `D`-adic order** -/
theorem le_one_of_integral {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D)
    {v : Valuation 𝕂 Γq} (hv : IsPadicExt D v) {y : 𝕂}
    (hy : ∃ p : (MvPolynomial (ZX m₁ m₂ m₃) ℂ)[X], p.Monic ∧ p.eval₂ polyBarHom y = 0) :
    v y ≤ 1 := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine Transfer.le_one_of_monic v (hp.map polyBarHom) (by rw [Polynomial.eval_map]; exact hpy) fun k => ?_
  rw [Polynomial.coeff_map, polyBarHom_apply]
  exact v_polyBar_le_one hD hv _

/-- **integral and rational ⇒ polynomial**: a finite product of elements of `K̄` integral over
`ℂ[z,x]` that lies in `ℂ(z,x)` is a polynomial (`ℂ[z,x]` is integrally closed); this is "`N(Y)` is a
polynomial" (hypothesis of `mixed_zero_of_poles`) -/
theorem poly_of_integral_rat {ι : Type*} (s : Finset ι) (f : ι → 𝕂)
    (hf : ∀ i ∈ s, ∃ p : (MvPolynomial (ZX m₁ m₂ m₃) ℂ)[X], p.Monic ∧ p.eval₂ polyBarHom (f i) = 0)
    (hrat : ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = ∏ i ∈ s, f i) :
    ∃ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ, polyBar P = ∏ i ∈ s, f i := by
  classical
  have hR : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) 𝕂 = polyBarHom := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) 𝕂]; rfl
  have hint : IsIntegral (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (∏ i ∈ s, f i) := by
    refine IsIntegral.prod _ fun i hi => ?_
    obtain ⟨p, hp, hpe⟩ := hf i hi
    exact ⟨p, hp, by rw [hR]; exact hpe⟩
  obtain ⟨c, hc⟩ := hrat
  rw [← hc, isIntegral_algebraMap_iff] at hint
  obtain ⟨P, hP⟩ := (IsIntegrallyClosed.isIntegral_iff (K := Kzx m₁ m₂ m₃)).1 hint
  exact ⟨P, by rw [← hc, ← hP]; rfl⟩

end S45

end Circle
