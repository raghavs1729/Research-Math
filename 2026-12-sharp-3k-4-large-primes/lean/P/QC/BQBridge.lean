import P.QC.QC2Resp
import P.QC.QC2Orbit
import P.S3.BQQuarterPt

/-!
# QC/BQBridge — `QC2.QuarterMultOne` from `QC2.QuarterResponse` (the field `qSimpleZero` removed)

The consumer `QC2.QuarterMultOne` is about a polar index `i₀` in the sense (`d_{i₀} = 1`, `IsPolarOn ED (Hgen) i₀`);
`S3.M17.quarterMultOneG` (`P/S3/BQQuarterPt.lean`, no named inputs) is about the graph polar index `sℓ`
(`GraphPolar`). The bridge (`w2-a6` l.931–937, "the polar index does not depend on the section"): the polar pair at
`𝒰 = quarterU ED (galOrbit ED i₀)` (`polar_i_QM` and `QuarterResponse`, as in `QC2.quarter_fi1Div`) puts the
orbit of `sℓ` into the active set of `𝒰` (`S45.TG.orbit_subset_active`), which lies in `galOrbit ED i₀`
(`QC.active_quarterU_subset`); so `sℓ ∈ galOrbit ED i₀` and every member of `galOrbit ED i₀` is a Galois
conjugate of `sℓ`. No activity of the orbit is assumed (that would be circular: the quarter chart derives it from `QuarterMultOne`).

**`quarterMultOne_of_response : QC2.QuarterResponse → QC2.QuarterMultOne`.** The assembler has `QuarterResponse`
proved (`response_A`), so `_root_.S3.M17Q.quarterMultOne_of H.qSimpleZero` can be replaced by
`BQB.quarterMultOne_of_response response_A`.
-/

noncomputable section

namespace Circle.BQB

/-- **`QC2.QuarterMultOne` from `QC2.QuarterResponse`** -/
theorem quarterMultOne_of_response (hR : QC2.QuarterResponse) : QC2.QuarterMultOne := by
  intro m₁ m₂ m₃ QM SD ED hd i₀ hd1 hpol mult hprod l s hs
  obtain ⟨sℓ, hG⟩ := _root_.S3.G16.graphPolar_exists QM.T (Circle.QD.quarter_nonempty3 QM)
    (QA.quarterUnitaryRankBound QM) SD.Rsp SD.hR ED
  have hU := QC2.quarterU_le ED (QC2.galOrbit ED i₀)
  have hP : _root_.S3.PolarAt QM.T SD.Rsp (quarterU ED (QC2.galOrbit ED i₀)) :=
    ⟨QC2.polar_i_QM QM SD _ hU, hR QM SD ED hd i₀ hd1 hpol⟩
  have hsub := S45.TG.orbit_subset_active ED hG hU hP
  have hℓ : sℓ ∈ QC2.galOrbit ED i₀ :=
    QC.active_quarterU_subset ED _ (hsub (_root_.S3.O15.mem_orbitSet_self ED sℓ))
  obtain ⟨σ, hσ⟩ := (QC2.galOrbit_isOrbit ED i₀).2 sℓ hℓ s hs
  exact _root_.S3.M17.quarterMultOneG QM SD ED hd sℓ hG mult hprod l s ⟨σ, hσ⟩

end Circle.BQB
