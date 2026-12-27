import P.S45.OrbFields
import P.S45.OrbScalarAlg

/-!
# S45/OrbScalar — `d = 1` at points for the active forms (`Iso3.OrbitScalarInput`)

Source: `w2-a6.tex` l.914–915 (`prop:w2-orbit`) with `lem:eigen`; used in `w2-a7.tex` l.253–255.

**Proved here (compiles, standard axioms).**
* `orbitScalarOfMult : OrbitScalarOfMult` — pure algebra in `V = D/K`: on a joint space of dimension `≤ 2` the
  `ω`-self-adjoint operator `A_a` is the scalar `μ` (`TriData.scalar_of_finrank_le_two`, `OrbScalarAlg.lean`).
* `orbitScalarInput_of`: `Iso3.OrbitScalarInput` from `Iso3.PtMultInput` (not an item of this block) and the inputs
  of `S3.O15.orbit15` (through `orbitDOne_of`).
-/

open Module MvPolynomial Circle S3

noncomputable section

namespace Circle.S45.Iso3

/-- **`Iso3.OrbitScalarOfMult`** -/
theorem orbitScalarOfMult : OrbitScalarOfMult := by
  intro m₁ m₂ m₃ T ED sℓ G hM hD
  obtain ⟨cZ, hcZ, h⟩ := hM
  refine ⟨cZ, hcZ, fun t v ρ vs A F hF a hg hc Lam hLam s hs μ ψ hPF => ?_⟩
  have h2 := h t v ρ vs A F hF a hg hc Lam hLam s μ ψ hPF
  rw [hD s hs] at h2
  exact TriData.scalar_of_finrank_le_two F.chartTri a μ ψ h2

/-- **`Iso3.OrbitScalarInput`** from the joint multiplicities at chart points and the inputs of `orbit15` -/
theorem orbitScalarInput_of (hM : PtMultInput) (hS : S3.Orb.SectionsInput) (hP : S3.O15.PolarInput)
    (hD : S3.O15.DegreeInput) : OrbitScalarInput := by
  intro m₁ m₂ m₃ MM D3 ED hd sℓ hG G _ _
  exact orbitScalarOfMult MM.T ED sℓ G (hM MM.T ED G) (orbitDOne_of hS hP hD MM D3 ED hd sℓ hG)

end Circle.S45.Iso3
