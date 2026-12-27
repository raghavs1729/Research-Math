import P.S45.CIPtLines
import P.Circle.Assemble.CircleMain
import P.S45.SepFacInputs
import P.S45.SepHPinned
import P.S45.SepHHomog
import P.S45.PoleTNB
import P.S45.PoleTNFinal
import P.S45.GraphGen
import P.S45.DistCanon
import P.S45.RootChartDefs
import P.S45.GenPointCircle
import P.S45.CIChartInputs
import P.S45.CIActGlue
import P.S45.CIActTwo
import P.S45.CIActFinal
import P.S45.CIActPt
import P.S45.GapGraph
import P.S45.GapMix
import P.S45.GapMult
import P.S45.ChartOneAll
import P.LibBundle.PuiseuxOne
import P.S45.FieldGen
import P.S45.LogEq
import P.S45.PdExist
import P.S45.IntegralLam
import P.S45.FieldDescent
import P.S45.EigenPoly
import P.Circle.Assemble.SepConjGlue

/-!
# Separation at the orbit used in the lower width bound

`sepPre_at hd hΔL` gives the separation data at the orbit of `lower_width_A`
under the band bound, with every degree at least one.
-/

noncomputable section

namespace CirclePlan.Assemble

open Circle Circle.S45 Circle.S45.Sep

/-- **skeleton of `sepPre` at an orbit with the band bound** -/
theorem sepPre_at {m₁ m₂ m₃ : ℕ} {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hd : ∀ s, 1 ≤ ED.d s) (hΔL : _root_.S3.O15.IsPositiveActiveL MM S3 ED Δ) :
    ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
      (pre : Sep.SepCoverPre MM S3 ED Δ Dx), Nonempty (Sep.SepExtraIn (pre.toIn hDx)) := by
  have hΔ := _root_.S3.O15.isPositiveActive_of_L hΔL
  have hm := MM.counts
  -- the orbit is the graph eigenform's (as in `activeVanish_at`)
  obtain ⟨sℓ, hG⟩ := _root_.S3.G16.graphPolar_exists MM.T (_root_.S3.nonempty3_of_MM MM) (Fuchs.unitaryRankBound MM)
    S3.Rsp S3.hR ED
  obtain ⟨dF, L, q₀, Q₀, η, hL, h⟩ := id hΔL
  have hsub : _root_.S3.O15.orbitSet ED sℓ ⊆ ↑Δ :=
    S45.TG.orbit_subset_of_posActiveAt (polar_A MM S3).1 hG hL h
  have hℓ : sℓ ∈ Δ := hsub (_root_.S3.O15.mem_orbitSet_self ED sℓ)
  have horb : ED.IsOrbit ↑Δ := h.2.2.1
  -- `IsPositiveActiveL → IsPositiveActiveB` (field reordering)
  have hB : IsPositiveActiveB MM S3 ED Δ := ⟨dF, L, q₀, Q₀, η, h.1, h.2.1, hL, h.2.2⟩
  obtain ⟨Dx, hDx⟩ := Circle.S45.exists_pdExt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  have hds : ED.d sℓ ≠ 0 := by have := hd sℓ; omega
  -- B4.3: the chart inputs (N), (C), (L), (Sub) at the distinguished eigenform `sℓ`
  -- `chartInputs_circle_S` : (N), (C), (L), (Sub) at `sℓ` with NO open input (the plane
  -- piece A4 in its scalar form, proved from the proved cover; gap_Act deleted)
  obtain ⟨N, hC, hLg, hSub⟩ := S45.chartInputs_circle_S S45.AlgBranch.holFDeriv Fuchs.unitaryRankBound
    stripTheorem_holds MM S3 (claim4_A MM) ED hd Dx hDx hΔ horb
    (fun s' hG' => S45.TG.orbit_subset_of_posActiveAt (polar_A MM S3).1 hG' hL h) hℓ
  let D := distinguished_of N hDx (jointDecomp_proof MM ED) horb hℓ hC hLg hSub
  have hlog := logEquations_of hDx D.AF hds D.S_ne D.logEq D.submersive
  have hU := conormalUnique_hU MM S3 ED Δ hΔ hℓ N sℓ hℓ
  -- B4.12 (ii) at `sℓ`: PROVED here from `prop:w2-mixed` at `D.AF` (`gap_mix`) by `alpha_algebraic_of` (B4.12 (i)),
  -- `integral_lam` (integrality of `λ(Y)`), `hiii` and `eigenform_field_ii_of`
  -- a separated focal chart and B3.16 at points
  obtain ⟨G, hGc, hsep, -, -, -, -, hgp⟩ := _root_.S3.CZ.exists_sepChart MM (claim4_A MM).le S3.G S3.hG
  have hlt : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), twoK MM.T < (omegaGen MM.T).rank := fun MM => by
    show twoK MM.T < twoR MM.T
    have := (claim1_proof Fuchs.unitaryRankBound MM).1
    omega
  have hGP := _root_.S3.GPt.graphPtInput_proved Fuchs.unitaryRankBound stripTheorem_holds branchVal_A hlt MM S3 ED hd
    sℓ hG
  -- `prop:w2-mixed` at `D.AF`: PROVED (`mix_of_chart`, with the value at `z = 1` from `distOne_of_graphPt_full`)
  obtain ⟨O⟩ := distOne_of_graphPt_full Fuchs.unitaryRankBound stripTheorem_holds MM S3 G hGc hsep
    (claim1_proof Fuchs.unitaryRankBound MM).1 hGP (_root_.S3.O15.mem_orbitSet_self ED sℓ) N hDx
    (LibBundle.puiseuxAtOne m₁ m₂ m₃)
  have ha : MM.T.A.mass < 1 / 2 := by
    have := Grid.mass_le_two_sevenths_of_claim1 MM (claim1_proof Fuchs.unitaryRankBound MM)
    linarith
  have hmix : ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
      Dx u (Dx v (Sval (Kbar m₁ m₂ m₃) MM.T D.AF.ρ D.AF.nv) / Sval (Kbar m₁ m₂ m₃) MM.T D.AF.ρ D.AF.nv) = 0 :=
    mix_of_chart hΔ ha (fun L => normGrid_at hd hΔL L 2)
      (tangentE_of MM S3 ED Δ hΔ (tangentGraph_at (claim4_A MM).le hΔL)
        (_root_.S3.activeGraphInput_proof MM S3 ED Δ (activeVanish_at hd hΔL)) (polarE_at hΔL))
      (polarE_at hΔL) hDx hℓ N hC hLg hSub O D.AF
  have hii : ∀ Y, PolyKernelField MM.T Y →
      ED.lam sℓ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃ :=
    eigenform_field_ii_of hDx sℓ (alphaLog (Kbar m₁ m₂ m₃) MM.T D.AF.nv)
      (fun j b => alpha_algebraic_of hDx D.AF D.S_ne hlog.2.1 hmix j b)
      (fun Y hY j => hlog.2.2.2 j _ (toBar_mem_kerF hY))
      (fun Y hY => integral_lam ED hY hds)
  -- the power root: the one-pole grid (with the scalar test) and `powerRootIn_of`
  have hOP := onePoleGridMMB_of (fun MM => by
      have hm' := MM.counts
      exact scalarTest_of MM.T (by omega) (by omega) (by omega) (claim1_proof Fuchs.unitaryRankBound MM))
    MM S3 ED Δ hB sℓ hℓ hii
  have hR := powerRootIn_of horb (galClosed_of_positive hΔ) hℓ hds hii hOP
  -- the root pinned by the chart: PROVED (`rootAtChart_of`, from `exists_root_atChart`)
  obtain ⟨w, hwE, hw, hroot⟩ := S45.rootAtChart_of Fuchs.unitaryRankBound stripTheorem_holds MM S3 G hGc hsep
    (claim1_proof Fuchs.unitaryRankBound MM).1 hGP (_root_.S3.O15.mem_orbitSet_self ED sℓ) N hDx horb hℓ hC D.AF hR
  -- B6: the graph points
  -- B6, the graph points: PROVED (`graphPointAt_of_sepChart`, `exists_graphPointAt`)
  have hB6 : ∀ i, ∃ y, GraphPointAt S3 D.AF w i y := S45.graphPointAt_of_sepChart Fuchs.unitaryRankBound
    stripTheorem_holds MM (claim4_A MM) S3 hGc hsep hgp (claim1_proof Fuchs.unitaryRankBound MM).1 hGP
    (_root_.S3.O15.mem_orbitSet_self ED sℓ) N hDx horb hℓ hC D.AF D.S_ne hlog.2.1 D.submersive hw
  have hfac := sepFactorExists_of_points hDx hℓ hw hB6
  -- the row: `u_i ∣ F_i(1, x)`
  -- the row: multiplicity one in the numerator of `S_*`
  -- the row, multiplicity one: PROVED (`gapMult_of`, along the leaf space of `lem:w2-dual`)
  have hmult : ∀ F : Fin 3 → Pwx m₁ m₂ m₃, (∀ i, IsSepFactor S3 D.AF w Δ.card i (F i)) →
      ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval (Kbar m₁ m₂ m₃) MM.T D.AF.ρ D.AF.nv * evw w Den = evw w Num →
        (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
        ∃ Num₁, Num = (∏ l, F l) * Num₁ ∧ ∀ l, ¬ F l ∣ Num₁ :=
    gapMult_of ⟨hDx, D.S_ne, hlog.2.1, D.submersive⟩ (Finset.card_pos.2 ⟨sℓ, hℓ⟩) hw hmix hB6
  -- row (2), `F_conj`: PROVED here (`sepConj_at`, SepConjGlue.lean: P1 at this orbit with `normGrid_at`, P2), from
  -- `SepInputsNC`, which carries `hmult`
  let inpNC : SepInputsNC MM S3 ED Δ Dx := ⟨sℓ, hℓ, D.AF, D.S_ne, hlog.2.1, hlog.2.2.1, hlog.2.2.2, hU, D.submersive,
    w, hwE, hw, chartAtOne_of_rootAtChart ⟨MM.minimal.1, MM.minimal.2.1, MM.minimal.2.2.1⟩ hroot, hfac, hmult⟩
  have hconj : SepConjAt S3 Δ.card := sepConj_at hd hΔL hDx (tangentGraph_at (claim4_A MM).le hΔL)
    (_root_.S3.activeGraphInput_proof MM S3 ED Δ (activeVanish_at hd hΔL)) (polarE_at hΔL)
    (fun L => normGrid_at hd hΔL L 1) inpNC
  -- the row `u_i ∣ F_i(1, x)`: PROVED (`graph_of_NC`), from `SepInputsNC` (so it rests on `hmult`)
  have hgraph : ∀ i p, IsSepFactor S3 D.AF w Δ.card i p → Circle.uPoly i ∣ atOne p := fun i p hp =>
    graph_of_NC hΔ hDx (tangentE_of MM S3 ED Δ hΔ (tangentGraph_at (claim4_A MM).le hΔL)
      (_root_.S3.activeGraphInput_proof MM S3 ED Δ (activeVanish_at hd hΔL)) (polarE_at hΔL)) inpNC i p hp
  let inp : SepInputsAt MM S3 ED Δ Dx G := ⟨sℓ, hℓ, D.AF, D.S_ne, hlog.2.1, hlog.2.2.1, hlog.2.2.2, hU,
    D.submersive, w, hwE, hw, hroot, hfac, hconj, hgraph, hmult⟩
  exact ⟨Dx, hDx, inp.toPreE.toPre hΔ, (inp.extra hΔ hDx).map (SepExtraH.toIn hDx)⟩

end CirclePlan.Assemble
