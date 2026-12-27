import P.QC.Separation
import P.QC.ProjEq
import P.QB.S3Trio

/-!
# QC/Chart — `FocalChartTrio` (Q17–Q18) and `ProjEqTrio` (Q20), the forms `QB.QuarterInputs3` consumes

* `focalChartTrio_proof : QB.FocalChartTrio` — for a trio with `S3Hyp`: the residual vector separates
  (`kappaIndep_of_product`, from the product structure), so the grid block's construction gives a
  separated response with the line property (`lineStructure_of_separation_t`), and the section 3 block's
  `focalChart_at` gives a focal chart for it at a generic point of `E`.
* `projEqTrio_proof : QB.ProjEqTrio` — `projectedEquations_of_t` with `2r = 2k + 2` and `b_D = b_E`.
-/

open Matrix Module MvPolynomial

noncomputable section

namespace Circle.QC

open S3 Grid

/-- **Q17–Q18 over a trio**, the statement `QB.FocalChartTrio` -/
theorem focalChartTrio_proof : QB.FocalChartTrio := by
  intro m₁ m₂ m₃ T hT
  have hn : Nonempty3 m₁ m₂ m₃ := ⟨by have := hT.counts.1; omega, by have := hT.counts.2.1; omega,
    by have := hT.counts.2.2; omega⟩
  have hbound : twoR T ≤ twoK T + 2 := hT.rank.le
  have hsep := kappaIndep_of_product T hT.counts hbound hT.j0 hT.bD.le
  obtain ⟨Rsp, hR⟩ := lineStructure_of_separation_t (⟨T, hT.counts⟩ : Lite m₁ m₂ m₃) ⟨hT.rank, hT.j0⟩ hsep
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := exists_generic_J T hn
  obtain ⟨c, hc, hden, hΦ⟩ := Phi_zero_eq_F T hn Rsp hR hJ hcard hc₁ hc₁A
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero'' (c * c₁) (mul_ne_zero hc hc₁)
  rw [eval_mul] at hx₀
  obtain ⟨G, -, hG⟩ := focalChart_at T hn Rsp hbound hJ hcard (S3.projE'_mem x₀)
    (hc₁A x₀ (right_ne_zero_of_mul hx₀)) (hden x₀ (left_ne_zero_of_mul hx₀)) hΦ
  exact ⟨Rsp, G, hR, hG⟩

/-- **Q20 over a trio**, the statement `QB.ProjEqTrio` -/
theorem projEqTrio_proof : QB.ProjEqTrio := by
  intro m₁ m₂ m₃ T hT Rsp G _ hG
  have hn : Nonempty3 m₁ m₂ m₃ := ⟨by have := hT.counts.1; omega, by have := hT.counts.2.1; omega,
    by have := hT.counts.2.2; omega⟩
  exact projectedEquations_of_t T hn hT.rank.le Rsp hT.bD.le G hG

end Circle.QC
