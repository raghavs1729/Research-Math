import P.Circle.Assemble.QuarterSkeleton

/-!
# Circle/Assemble/QuarterFinal — Theorem B′ (small form)

`QuarterOpenHyps` has no field left. `qSepPre` is discharged at its only use, `coverItem_A`. That use is at a polar
orbit: `QC2.quarter_orbit_explicit` gives `i₀` with `d i₀ = 1` and `IsPolarOn`, and the orbit is `galOrbit ED i₀`.
There the field comes from `qSepPre_skelP` (`QuarterSkeleton.lean`, no open input), whose scalar and cover go through
`BQC.scalarT_of_pre_atF` and `BQC.coverP_at`. `qCoverAbs` is discharged at its only use, `upperWidthItem_A`, by
`qCoverAbs_skel`, whose orbit is again the polar orbit of `quarter_orbit_explicit`. `coverItem_A`,
`upperWidthItem_A` and `quarter_of` were moved here from `QuarterMain.lean` with their statements unchanged
(`coverItem_A` no longer takes `H`). `quarter_final : CirclePlan.QuarterTheoremSmall := quarter_of ⟨⟩`.
-/

noncomputable section

namespace CirclePlan.Assemble

open Circle

/-- Q21-Q34, `quarter_cover`: at the polar orbit of `quarter_orbit_explicit`, the scalar and the cover from
`qSepPre_skelP` -/
theorem coverItem_A : QB.CoverItem := by
  intro hQU m₁ m₂ m₃ QM S3
  refine QB.quarter_cover' (fun _ _ _ _ QM S3 => ?_) hQU QM S3
  obtain ⟨ED₀⟩ := exists_eigenData QM.T
  obtain ⟨i₀, hd1, hpol, hact, -⟩ := QC2.quarter_orbit_explicit QD.quarterTangency _root_.S3.QP.quarterPolar
    response_A (BQB.quarterMultOne_of_response response_A) QM S3 (pruneED ED₀) (pruneED_d ED₀)
  obtain ⟨Dx, hDx, pre, ⟨ex⟩, -⟩ := qSepPre_skelP QM S3 (pruneED ED₀) (pruneED_d ED₀) i₀ hd1 hpol hact
  obtain ⟨q, -⟩ := BQC.scalarT_of_pre_atF hact hDx pre ex
  obtain ⟨qc, -⟩ := BQC.coverP_at normEstimateCP_A response_A QD.quarterTangentEPD_proved QM S3 (pruneED ED₀)
    (pruneED_d ED₀) i₀ hd1 hpol hact q
  exact ⟨qc⟩

/-- Q35-Q38, `quarter_upper_width`, through the chain over the cover's own `F` (`q37StrongA_of'`,
`q37IncidenceLA_proof` with the four proved blocks, `q36GaloisAbs_proof`) -/
theorem upperWidthItem_A (H : QuarterOpenHyps) : QB.UpperWidthItem := fun hQU _ _ _ QM S3 l =>
  have hgen : QE2.Q37GenericA := QE2.q37GenericA_of2 (QE2.q37Generic2A_of
    (QF.q35Generic_of_fi (fun QM S l _ => fi1_Q H QM S l) QF2.q35Fi_proved)
    (QB.q36Phases_of (QB.q36PhaseSimple_of QF.q36RootSimple_proved) (QB.q36PhaseDisjoint_of QF.q36RootSimple_proved))
    (QE2.q36MonodromyA_of QF.q36RootSimple_proved Mono.QGal.q36GaloisAbs_proof))
  QB.quarter_upper_width' (QE2.q37StrongA_of' qCoverAbs_skel hgen
      (QE2.q37IncidenceLA_proof (fun _ _ _ _ QM S => fun l => fi1_Q H QM S l) charts_Q
        (fun _ _ _ _ QM S => fun l => (QD.quarterTangency QM S l).1) hgen))
    (QB.q38DegreeZero_of (QB.q38Section_of LibBundle.qb_bundleSections (QB.q38Det_of2 (QB.q38Det2_of3 QE.q38Det3_proof)))) hQU QM S3 l

/-- **Theorem B' (small form) from the open statements** -/
theorem quarter_of (H : QuarterOpenHyps) : CirclePlan.QuarterTheoremSmall :=
  QB.quarterTheoremSmall_of_itemProps s3Item_A coverItem_A (upperWidthItem_A H) QA.quarterUnitaryRankBound

/-- **Theorem B′ (small form)** -/
theorem quarter_final : CirclePlan.QuarterTheoremSmall := quarter_of ⟨⟩

end CirclePlan.Assemble

#print axioms CirclePlan.Assemble.quarter_of
#print axioms CirclePlan.Assemble.quarter_final
