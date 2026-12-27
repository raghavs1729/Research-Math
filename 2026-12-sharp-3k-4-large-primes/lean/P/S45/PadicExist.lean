import P.S45.IntExp
import P.S45.PdExist

/-!
# S45/PadicExist — an extension of the `D`-adic order to `K̄` exists

For `D ∈ ℂ[z,x]` irreducible involving some `x_a`: `exists_padicExt_D`. From the simple point
(`exists_simple_point`), the Puiseux embedding (`HT.exists_iota_D`, `HT.isPadicExt_w`) and the
derivations of `exists_pdExt`. This discharges (as `exists_padicExt_D`) the hypothesis "some extension exists" of
`tangent_b_product`; without it tangency hypothesis (quantified over all extensions)
would be vacuous.

Build: **leaf** importing `IntExp` (do not `lake build` it, compile it with
`lake env lean P/S45/PadicExist.lean -o … -i …`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **an extension of the `D`-adic order exists** -/
theorem exists_padicExt_D {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D)
    (hDx : ∃ a, some a ∈ D.vars) : ∃ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt D v := by
  obtain ⟨Dx, hpd⟩ := exists_pdExt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  obtain ⟨a, ha⟩ := hDx
  obtain ⟨ξ, h1, h2, h3⟩ := exists_simple_point hD ha
  obtain ⟨ι, -, hιp, -⟩ := HT.exists_iota_D hpd hD a ξ h1 h2 h3
  exact ⟨_, HT.isPadicExt_w hD a ξ h1 h2 h3 ι hιp⟩

end S45

end Circle
