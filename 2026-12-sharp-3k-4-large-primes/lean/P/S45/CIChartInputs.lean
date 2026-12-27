import P.S45.CISpec
import P.S45.CIDistConj
import P.S45.PtCAct
import P.S45.Chart4Inputs

/-!
# S45/CIChartInputs — the four chart inputs at the distinguished eigenform, from `ChartActive` on generic sub-charts

`ChartActiveG G T t v`: at the chart point `(t, v)` some `ChartTriFacts` carries `ChartActive` (the
activity interface of `prop:w2-tri` (iii), `eq:w2-isoU`; `IsoChart`). `chartInputs_circle`: at a matched minimum
(all `d ≥ 1`), for every `Dx` extending `∂/∂x`, an orbit `Δ` (with `orbitSet ED s' ⊆ Δ` for every `s'` with
`GraphPolar`, as `orbit_subset_of_posActiveAt` gives for a positive-active `Δ`) and `sℓ ∈ Δ`:
`∃ N : DistNormal ED sℓ, DistConst ED Dx sℓ ∧ DistLog N Dx ∧ DistSub N Dx` — the targets `gap_N`, `gap_C`, `gap_L`,
`gap_Sub` of the `sepPre` skeleton — provided `ChartActiveG` holds on generic sub-charts of every separated focal
chart (`hAct`). Route: `chartSpec_circle` (item 1, with `Ψ = ChartActiveG`), `HC_of_cover_active` (`HC`),
`chartInputs_of_spec` at the `s₀` of the cover, `chartInputs_conj` from `s₀` to `sℓ` (both in `Δ`).
-/

open Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- some `ChartTriFacts` at the chart point carries `ChartActive` -/
def ChartActiveG (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∃ (ρ' : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))
    (CF : ChartTriFacts G T t v ρ' vs A), ChartActive CF

set_option maxHeartbeats 1600000 in
/-- **the chart inputs (N), (C), (L), (Sub) at the distinguished eigenform**, from `ChartActive` generically -/
theorem chartInputs_circle (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    (hAct : ∀ G, IsFocalChart MM.T S3d.Rsp G → S3.Sep G →
      BranchLib.OnGenericSub G (ChartActiveG G MM.T))
    {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ)
    (hsubΔ : ∀ s', _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED s' → _root_.S3.O15.orbitSet ED s' ⊆ ↑Δ)
    {sℓ : Fin ED.n} (hℓ : sℓ ∈ Δ) :
    ∃ N : DistNormal ED sℓ, DistConst ED Dx sℓ ∧ DistLog N Dx ∧ DistSub N Dx := by
  obtain ⟨G, sℓ', s₀, hP, hs₀, k, f, Sp, hcl, hSD, e, he, rt, b, hb, hbK, hbsp, hzi, hci, HN, HSub, HLog, J, CC,
    hwK, hker, hA⟩ := chartSpec_circle hHol hU hstrip MM S3d hb4 ED hd Dx hDx (fun G => ChartActiveG G MM.T) hAct
  have HC := HC_of_cover_active Sp rt b hb s₀ J CC hwK hker hA
  have h₀ := chartInputs_of_spec Sp hcl hSD e he rt b hb hbK hbsp hzi s₀ hci HN HSub HLog HC
  exact chartInputs_conj hDx horb (hsubΔ sℓ' hP hs₀) hℓ h₀

end S45

end Circle
