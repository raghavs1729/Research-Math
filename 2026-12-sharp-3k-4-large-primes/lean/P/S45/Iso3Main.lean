import P.S45.Iso3Plane
import P.S45.Iso3LoopD

/-!
# S45/Iso3Main — the reduction of `ChartActive F` to the inputs at points (block (III), assembly)

`chartActiveReductionAt`: `Iso3.ChartActiveReductionAt MM D3 ED sℓ G` (statement in `Iso3Stmt`), from the three
clauses `plane_of` (`Iso3Plane`), `two_of` (`Iso3Two`), `loop_of` and `exists_loopOmega` (`Iso3LoopD`).
`chartActiveReduction`: `Iso3.ChartActiveReduction`.
`triNilpAt_of_points`: B4.2 at the chart point (`TriNilpAt`) from the inputs at points.
-/

open Module MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Iso3

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m₁ m₂ m₃ : ℕ}

/-- **the reduction of `ChartActive F` at one chart** -/
theorem chartActiveReductionAt (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T)
    (sℓ : Fin ED.n) (G : FocalChart m₁ m₂ m₃) : ChartActiveReductionAt MM D3 ED sℓ G := by
  intro hG hPB hE hD hO hC hS hL hfc hsep
  obtain ⟨cP, hcP, hplane⟩ := plane_of hS hL
  obtain ⟨cT, hcT, htwo⟩ := two_of MM D3 ED sℓ G hG hE hO hC hfc hsep
  obtain ⟨cL, hcL, hloop⟩ := loop_of sℓ hPB hD hC
  refine ⟨cL * (cP * cT), mul_ne_zero hcL (mul_ne_zero hcP hcT), fun t v ρ vs A F PF hPt hSl => ?_⟩
  obtain ⟨Ω, hΩ, hne, hgood, hrot⟩ := exists_loopOmega F (cL * (cP * cT))
  refine ⟨Ω, hΩ, hne hSl, fun a ha => (hgood a ha).1, fun a ha => ⟨Act ED sℓ F a, ?_, ?_, ?_⟩⟩
  · exact fun μ ψ hA => hplane t v ρ vs A F PF hPt a (hgood a ha).mul_right.mul_left μ ψ hA
  · exact htwo t v ρ vs A F PF hPt a (hgood a ha).mul_right.mul_right
  · exact hloop t v ρ vs A F PF hPt (cP * cT) a (hrot a ha)

/-- **the reduction of `ChartActive F`** -/
theorem chartActiveReduction : ChartActiveReduction :=
  chartActiveReduction_of_at fun MM D3 ED sℓ G => chartActiveReductionAt MM D3 ED sℓ G

end Iso3

end S45

end Circle
