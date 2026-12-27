import P.S45.CIActGlue
import P.S45.CIActTwo
import P.S45.CIActCover

/-!
# S45/CIActFinal — the chart inputs at the distinguished eigenform with gap_Act reduced to (A4)

`chartInputs_circle_A4`: `chartInputs_circle` with its open input `hAct` replaced by (A4) alone,
`ActPlanePiece MM S3d ED` (`OrbitScalar ∧ OrbitLines` for every graph eigenform and focal separated chart,
`w2-a7.tex` l.253–264). (A5) is `actTwo_of_posActive` (from `IsPositiveActive`), (v) is `actCover_proof`, the loop
is `loop_of` with `pathBranch`.
-/

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **the chart inputs (N), (C), (L), (Sub) at the distinguished eigenform**, with gap_Act reduced to (A4) -/
theorem chartInputs_circle_A4 (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3d ED Δ) (h4 : ActPlanePiece MM S3d ED)
    (horb : ED.IsOrbit ↑Δ)
    (hsubΔ : ∀ s', _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED s' → _root_.S3.O15.orbitSet ED s' ⊆ ↑Δ)
    {sℓ : Fin ED.n} (hℓ : sℓ ∈ Δ) :
    ∃ N : DistNormal ED sℓ, DistConst ED Dx sℓ ∧ DistLog N Dx ∧ DistSub N Dx :=
  chartInputs_circle_act hHol hU hstrip MM S3d hb4 ED hd Dx hDx
    (actPieces_of hd hΔ h4 (actCover_proof MM S3d ED)) horb hsubΔ hℓ

end S45

end Circle
