import P.Circle.ActiveStatements
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field

/-!
# S45/PdExist — the derivations `Dx a` of `K̄` extending `∂/∂x_a` exist

`PdExt Dx` is a hypothesis of every valuation-side statement; the original statements
(`tangentDivisor`, `poleOrder`, …) do not provide `Dx`. Here: `exists_pdExt`. Proof: `ℂ[z,x] → ℂ(z,x)`
(localization) and `ℂ(z,x) → K̄` (separable algebraic) are formally étale, so
`Ω_{K̄/ℂ} = K̄ ⊗_{ℂ[z,x]} Ω_{ℂ[z,x]/ℂ}` (`KaehlerDifferential.isBaseChange_of_formallyEtale`); `∂/∂x_a`
extends by base change.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

instance etale_poly_kbar : Algebra.FormallyEtale (MvPolynomial (ZX m₁ m₂ m₃) ℂ) 𝕂 := by
  have : Algebra.FormallyEtale (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale (Kzx m₁ m₂ m₃) 𝕂 := Algebra.FormallyEtale.of_isSeparable _ _
  exact Algebra.FormallyEtale.comp _ (Kzx m₁ m₂ m₃) _

/-- **existence of the extended partial derivatives** -/
theorem exists_pdExt : ∃ Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂, PdExt Dx := by
  let Rx := MvPolynomial (ZX m₁ m₂ m₃) ℂ
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale ℂ Rx 𝕂
  let δ : Idx m₁ m₂ m₃ → Derivation ℂ Rx 𝕂 := fun a =>
    (Algebra.linearMap Rx 𝕂).compDer (pderiv (some a))
  refine ⟨fun a => (hb.lift (δ a).liftKaehlerDifferential).compDer (KaehlerDifferential.D ℂ 𝕂),
    fun a f => ?_⟩
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  show (hb.lift (δ a).liftKaehlerDifferential) (KaehlerDifferential.D ℂ 𝕂 (algebraMap Rx 𝕂 f)) = _
  rw [← KaehlerDifferential.map_D ℂ ℂ Rx 𝕂, hb.lift_eq, Derivation.liftKaehlerDifferential_comp_D]
  rfl

end S45

end Circle
