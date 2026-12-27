import P.Circle.Assemble.SepPreSkeleton

/-!
# Circle/Assemble/CircleFinal — Theorem A

`lower_width_A` and `circle_of` (moved here from `CircleMain.lean`, statements unchanged): the last field `sepPre`
of `CircleOpenHyps` is discharged at its only use (`lower_width_A`, an `IsPositiveActiveL` orbit with all `d ≥ 1`)
by `sepPre_at` (`SepPreSkeleton.lean`, no open input), so `CircleOpenHyps` has no field left and
`circle_final : CirclePlan.CircleTheorem := circle_of ⟨⟩`.
-/

noncomputable section

namespace CirclePlan.Assemble

open Circle

/-- B5.2, the lower bound for two of the widths (`sepPre` discharged at this, its only use, by `sepPre_at`: the
orbit here is `IsPositiveActiveL` with all `d ≥ 1`, from `orbitL_A`) -/
theorem lower_width_A (H : CircleOpenHyps) {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) :
    ∃ l l' : Fin 3, l ≠ l' ∧ 1 - 2 * MM.T.A.mass < width MM.T 1 (S3.f l) ∧
      1 - 2 * MM.T.A.mass < width MM.T 1 (S3.f l') := by
  obtain ⟨ED₀⟩ := exists_eigenData MM.T
  set ED := pruneED ED₀
  obtain ⟨Δ, hΔL⟩ := orbitL_A H MM S3 ED (pruneED_d ED₀)
  have hΔ := _root_.S3.O15.isPositiveActive_of_L hΔL
  obtain ⟨cd⟩ := cover_at hΔ (fun L => normGrid_at (pruneED_d ED₀) hΔL L 1) (tangentGraph_at (claim4_A MM).le hΔL)
    (_root_.S3.activeGraphInput_proof MM S3 ED Δ (activeVanish_at (pruneED_d ED₀) hΔL)) (polarE_at hΔL)
    (sepPre_at (pruneED_d ED₀) hΔL)
  have hm := MM.counts
  have ha : MM.T.A.mass ≤ 2 / 7 :=
    Grid.mass_le_two_sevenths_of_claim1 MM (claim1_proof Fuchs.unitaryRankBound MM)
  exact S45.lower_width_of (Reduction.rectLeast_holds) MM (by linarith)
    (S45.cover_factorization_of cd (fun l => (S3.hf l).2.1) (by linarith) (by omega) (by omega) (by omega))

/-- **Theorem A from the open statements** -/
theorem circle_of (H : CircleOpenHyps) : CirclePlan.CircleTheorem := by
  refine Reduction.circleTheorem_of_no_matchedMinimum_holds circleSumsetIneq_holds stripTheorem_holds
    fun m₁ m₂ m₃ => ⟨fun MM₀ => ?_⟩
  obtain ⟨MM, hpos⟩ := exists_nonneg MM₀
  have hU : UnitaryRankBound := Fuchs.unitaryRankBound
  have hc1 := claim1_proof hU MM
  exact S5c.no_matchedMinimum_s5e' MM hpos (Grid.lineStructure_of_claim1 MM hc1)
    (fun Rsp hR => S3.focalGraph_exists_statement hU MM Rsp hR)
    (fun Rsp hR G hG => S3.projectedEquations_statement (fun MM => (claim4_A MM).le) hU stripTheorem_holds
      MM Rsp hR G hG)
    (lower_width_A H MM) hc1.1 (specialization_A H MM) (fun S => _root_.S3.charts_proof hU MM S)
    (fun S => _root_.S3.tangencyB39_proof Circle.S45.AlgBranch.holFDeriv Circle.S45.AlgBranch.gaussLinearFibre hU stripTheorem_holds MM S (claim4_A MM) hc1.1)
    (fun S i => Mono.galoisSwapInput_of_rootHyp MM.T i 1 (S.f i)
      (S5c.rootHyp_of MM S i (exists_mem_list MM i) (specialization_A H MM S i)))
    (fun S3 i => S5c.galoisTwoTransInput_large LibBundle.s5_lTensor MM S3 (specialization_A H MM S3) i)
    LibBundle.s5_saturatedSection'

/-- **Theorem A** -/
theorem circle_final : CirclePlan.CircleTheorem := circle_of ⟨⟩

end CirclePlan.Assemble

#print axioms CirclePlan.Assemble.circle_of
#print axioms CirclePlan.Assemble.circle_final
