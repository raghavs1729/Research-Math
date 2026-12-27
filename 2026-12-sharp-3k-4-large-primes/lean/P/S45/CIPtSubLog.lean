import P.S45.CIChartOpen
import P.S45.Pt3Sub
import P.S45.Pt4Log

/-!
# S45/CIPtSubLog — `PtSub` and `PtLog` on the corrected chart (items 2, 3 of the chart-input item)

ptchart3/4's `ptSub_of_chart` (`Pt3Sub`) and `ptLog_of_chart` (`Pt4Log`) take an arbitrary `ChartOpen` together
with `htz`, `hinv`, `hzs`; so far these were supplied only by `exists_chartOpenRS`, whose hypothesis
`GraphChartAtRS` is unsatisfiable. `chartOpen_ptSubLog`: from the corrected `S3.G16.GraphChartAtRSC`
(`exists_chartOpenRSC`, `CIChartOpen`) one chart on an open set such that on every open `V ⊆ C.U` on which `Kp` is
the rescaled `K_y`, `PtSub T e V Kp` and `PtLog T e V Kp` hold. The chart also carries `htz`, `hinv`, `hzs`.
Stated for an arbitrary trio `T` (circle and quarter).
-/

open Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **`PtSub` and `PtLog` on the corrected chart** -/
theorem chartOpen_ptSubLog {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hn : S3.Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : S3.Sep G)
    (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1)
    {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i) {ED : EigenData T} {Δ : Set (Fin ED.n)}
    (hGC : S3.G16.GraphChartAtRSC T G ED Δ) {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop}
    (hΦ : ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v → Φ t v)
    (hΦF : ∀ t v, Φ t v → ∃ ρ, PtFacts G T t v ρ) (hΦH : ∀ t v, Φ t v → HessPt G T t v) :
    ∃ C : ChartOpen T G e ED Δ Φ,
      (∀ p ∈ C.U, ∀ q ∈ C.U, p none = q none → C.tt p = C.tt q) ∧
      (∀ p ∈ C.U, ∃ ε > 0, ∃ P' : (Idx m₁ m₂ m₃ → ℂ) → (ZX m₁ m₂ m₃ → ℂ),
        DifferentiableOn ℂ P' (Metric.ball (C.vv p) ε) ∧ P' (C.vv p) = p ∧
        ∀ v' ∈ Metric.ball (C.vv p) ε, (∀ l, listSum l v' = 0) →
          P' v' ∈ C.U ∧ P' v' none = p none ∧ C.vv (P' v') = v') ∧
      (∀ p ∈ C.U, ∀ l, listSum l (C.vv p) = 0) ∧
      ∀ (V : Set (ZX m₁ m₂ m₃ → ℂ)) (Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
        IsOpen V → V ⊆ C.U →
        (∀ p ∈ V, Kp p = (LinearMap.ker (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map
          (scl T (C.tt p))) →
        PtSub T e V Kp ∧ PtLog T e V Kp := by
  obtain ⟨C, htz, hinv, hzs⟩ := exists_chartOpenRSC hG hε he hGC hΦ
  refine ⟨C, htz, hinv, hzs, fun V Kp hVo hV hK => ⟨?_, ?_⟩⟩
  · exact ptSub_of_chart hG hsep hε he C hΦF htz hinv hzs hVo hV hK
  · exact ptLog_of_chart hn hG hsep he C hΦF hΦH htz hVo hV hK

end S45

end Circle
