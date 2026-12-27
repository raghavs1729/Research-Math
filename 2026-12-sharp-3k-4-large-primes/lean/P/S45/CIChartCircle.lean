import P.S45.CIPtSubLog
import P.S45.BranchLibTrans
import P.S3.BQGraphJoin

/-!
# S45/CIChartCircle — the corrected chart at a matched minimum, with `PtSub` and `PtLog`

`ptFacts_generic`: `∃ ρ, PtFacts G T t v ρ` holds on generic sub-charts of every separated focal chart (conclusions
(i), (ii), (iv), (v) of `S3.normalMaps_generic`; the sub-chart has the same `p`, so its `Kker`, `nu`, `y`,
`H0`, `ωth` are those of `G`).

`chartOpen_circle`: at a matched minimum (all `d ≥ 1`), one separated focal chart `G` (`exists_goodChart`: a
generic sub-chart of `exists_sepChart`, with `CentralInput`), an index `sℓ'` with `GraphPolar`, and a chart
on an open set for `Δ = orbitSet ED sℓ'` (`exists_chartOpenRSC` with `graphChartAtRSC_at`) whose points carry
`PtFacts`, `HessPt` and any further property `Ψ G` that holds on generic sub-charts of every separated focal chart;
with `htz`, `hinv`, `hzs`, and `PtSub`, `PtLog` on every open `V ⊆ C.U` on which `Kp` is the rescaled `K_y`.
-/

open Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- `PtFacts` on generic sub-charts of a separated focal chart -/
theorem ptFacts_generic (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G) (hsep : S3.Sep G) :
    BranchLib.OnGenericSub G fun t v => ∃ ρ, PtFacts G MM.T t v ρ := by
  obtain ⟨c, hc, H⟩ := S3.normalMaps_generic hHol hU hstrip MM Rsp G hG hsep
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, -, ρ, -, -, hpts⟩ := H x hx hxρ
  refine ⟨δ, hδ, fun t v hpt => ?_⟩
  obtain ⟨hρ0, hi, hii, -, hiv, hv, -⟩ := hpts t v hpt
  exact ⟨ρ t v, ⟨norm_pos_iff.1 hpt.1, hρ0, hi, hii, hiv, hv⟩⟩

/-- `HessPt` on generic sub-charts (`hessPt_generic`, in the shape `OnGenericSub`) -/
theorem hessPt_onGeneric (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G) (hsep : S3.Sep G) (hb4 : bDs MM.T = bEs MM.T) :
    BranchLib.OnGenericSub G fun t v => HessPt G MM.T t v := by
  obtain ⟨c, hc, H⟩ := hessPt_generic hU hstrip MM Rsp G hG hsep hb4
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, H'⟩ := H x hx hxρ
  exact ⟨δ, hδ, fun t v hpt => (H' t v hpt).2⟩

set_option maxHeartbeats 1600000 in
/-- **the corrected chart at a matched minimum, with `PtSub` and `PtLog`** -/
theorem chartOpen_circle (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s) {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i)
    (Ψ : FocalChart m₁ m₂ m₃ → ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop)
    (hΨ : ∀ G, IsFocalChart MM.T S3d.Rsp G → S3.Sep G → BranchLib.OnGenericSub G (Ψ G)) :
    ∃ (G : FocalChart m₁ m₂ m₃) (sℓ' : Fin ED.n), IsFocalChart MM.T S3d.Rsp G ∧ S3.Sep G ∧
      _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED sℓ' ∧
      ∃ C : ChartOpen MM.T G e ED (_root_.S3.O15.orbitSet ED sℓ')
          (fun t v => ((∃ ρ, PtFacts G MM.T t v ρ) ∧ HessPt G MM.T t v) ∧ Ψ G t v),
        (∀ p ∈ C.U, ∀ q ∈ C.U, p none = q none → C.tt p = C.tt q) ∧
        (∀ p ∈ C.U, ∃ ε > 0, ∃ P' : (Idx m₁ m₂ m₃ → ℂ) → (ZX m₁ m₂ m₃ → ℂ),
          DifferentiableOn ℂ P' (Metric.ball (C.vv p) ε) ∧ P' (C.vv p) = p ∧
          ∀ v' ∈ Metric.ball (C.vv p) ε, (∀ l, listSum l v' = 0) →
            P' v' ∈ C.U ∧ P' v' none = p none ∧ C.vv (P' v') = v') ∧
        (∀ p ∈ C.U, ∀ l, listSum l (C.vv p) = 0) ∧
        ∀ (V : Set (ZX m₁ m₂ m₃ → ℂ)) (Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
          IsOpen V → V ⊆ C.U →
          (∀ p ∈ V, Kp p = (LinearMap.ker (MM.T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map
            (scl MM.T (C.tt p))) →
          PtSub MM.T e V Kp ∧ PtLog MM.T e V Kp := by
  have hn := _root_.S3.nonempty3_of_MM MM
  have hε := _root_.S3.M17.listSum_eVec_one hn
  obtain ⟨G, hG, hsep, hCI, -, -⟩ := _root_.S3.M17.exists_goodChart hHol hU hstrip MM S3d hb4.le
  obtain ⟨sℓ', hP, hchart⟩ := _root_.S3.G16.graphChartAtRSC_at hU MM S3d ED hd
  have hΦ := BranchLib.generic_and
    (BranchLib.generic_and (ptFacts_generic hHol hU hstrip MM S3d.Rsp G hG hsep)
      (hessPt_onGeneric hU hstrip MM S3d.Rsp G hG hsep hb4)) (hΨ G hG hsep)
  obtain ⟨C, htz, hinv, hzs, hSL⟩ := chartOpen_ptSubLog hn hG hsep hε he (hchart G hG hsep hCI) hΦ
    (fun t v h => h.1.1) (fun t v h => h.1.2)
  exact ⟨G, sℓ', hG, hsep, hP, C, htz, hinv, hzs, hSL⟩

end S45

end Circle
