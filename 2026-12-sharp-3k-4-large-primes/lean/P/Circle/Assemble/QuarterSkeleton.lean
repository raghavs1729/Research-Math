import P.Circle.Assemble.QuarterMain
import P.Circle.Assemble.QCoverPolar
import P.QD.BQVan
import P.QD.Dist
import P.QD.QChartH
import P.QD.QChartHProof
import P.Circle.Assemble.QChartS
import P.Circle.Assemble.QNonGx
import P.Circle.Assemble.QUnivGlue
import P.S45.QPoleII
import P.S45.QNoPole
import P.S45.QPerBranch
import P.S45.QOnePoleProducer
import P.QD.QSepCover
import P.QD.QGPolarOrbit
import P.QD.QGSeedFinal
import P.QD.QGAdapters
import P.S45.RootChartOne
import P.S45.PCoverGrid
import P.S45.SepFacConj
import P.S45.IntegralLam
import P.S45.FieldDescent
import P.S45.EigenPoly
import P.S45.LogEq
import P.S45.SepHHomogT
import P.S45.PdExist
import P.QD.QGraphPoint
import P.QD.QSepFactor
import P.QD.QGraphPointAbs
import P.S45.GraphCore
import P.S45.MixCore
import P.S45.DistOneCT
import P.S45.GapMult
import P.S45.PCoverGridK

/-!
# Separation for the quarter theorem

`QuarterFinal.lean` uses `qSepPre_skelP` and `qCoverAbs_skel`. The polar facts (`PolarAt` at `quarterU`, quarter B4.7 (a),(b),(d), the norm
count) hold only at the polar orbit `galOrbit ED i₀`, and the cover reads the scalar input only there. So
`qSepPre_skelP` proves the conclusion of the field `qSepPre` at the polar orbits (all `d ≥ 1`, `d_{i₀} = 1`, `i₀` polar),
the form `Assemble/QCoverPolar.lean`'s `cover_final_PDP` consumes; the field itself (every active orbit) would be
discharged at its use as `sepPre_at` is (decision, not done here).

* `qSepPre_skelP`: `QSepInputsNC` built from the distinguished form, the root wiring of this file,
  and `q_sepExtraIn_NC` (F_conj by `q_F_conj`: P1 at the quarter + P2; homogeneity `low_homog_T`; value at one `hchart`),
  with the polar-orbit suppliers of `graphCoverAt_polar`.
* `qCoverAbs_skel`: `QE2.CoverItemAbs` from `cover_final_PDP` with `qSepPre_skelP` and `AbsF` of the factors.
-/

noncomputable section

namespace CirclePlan.Assemble

open Circle Circle.QD Circle.S45 Circle.S45.Sep

/-- the norm estimate at the polar orbits (the chain inside `cover_final_PD`, verbatim) -/
theorem normEstimateCP_A : QD3.NormEstimateCP := by
  open QD3 QD QD2 QC S45 Circle.QSect in
  exact normEstimateP_of_spec (normSpecP_of_Z (normSpecZP_of_section
    (quarterSectionNormInputP_of_some (q29SomeP_of_split (Circle.QSect.quarterSectionY0P_of degU0_A
      _root_.S3.QP.quarterPolarB (fun QM => QC.AlgBranchQG.quarterGroupInput QM))
      (quarterTranslates_of quarterTranslatesGalois quarterTranslatesForm)) (polesInput_of_split
        QD3.quarterNormPolyInput QP.quarterPolesZeroInf
        (QP.quarterPolesSimple_of _root_.S3.QP.quarterPolarExists _root_.S3.QP.quarterPolarB)))
    noConstantPointS))

/-- **skeleton of `qSepPre` at a polar orbit** (open inputs: the `qgap_*` below) -/
theorem qSepPre_skelP {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hd1 : ED.d i₀ = 1) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀)
    (hΔ : IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀)) :
    ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
      (pre : QD.QSepCoverPre QM S3 ED (QC2.galOrbit ED i₀) Dx), Nonempty (QD.QSepExtraIn (pre.toIn hDx)) ∧
        ∀ l, QE2.AbsF ((pre.toIn hDx).F l) := by
  set Δ := QC2.galOrbit ED i₀ with hΔdef
  -- the quarter chart inputs (N), (C), (L), (Sub) (section 4 at the quarter)
  have hP := BQC.polarAt_orbit response_A S3 ED hd i₀ hd1 hpol
  -- the quarter chart inputs (N), (C), (L), (Sub) at `Δ`: PROVED, no open input (`quarterChartInputAt_S`, QChartS.lean:
  -- the chain with `chartActive_of_omegaPtS` and `planePtTrioS` over the quarter trio)
  have qgap_chartH : QuarterChartInputAt QM S3 ED Δ := quarterChartInputAt_S QM S3 ED hd hΔ hP
  obtain ⟨Dx, hDx⟩ := Circle.S45.exists_pdExt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  -- the chart inputs at `s₀`, unpacked (`quarterDistinguished_of_chart`, body)
  obtain ⟨s₀, hs₀, N, hN⟩ := qgap_chartH
  obtain ⟨hC, hLg, hSub⟩ := hN Dx hDx
  obtain ⟨h₁, h₂, h₃⟩ := quarter_pos QM
  let D₀ := distinguished_of N hDx (jointDecomp_of ED h₁ h₂ h₃) hΔ.1 hs₀ hC hLg hSub
  have hE : QTangentEAt ED Δ := quarterTangentEPD_proved QM S3 ED _ hd hΔ hP
  have hU := conormalUnique_of_chartAt hΔ hs₀ N s₀ hs₀
  have hdc : 0 < Δ.card := Finset.card_pos.2 ⟨s₀, hs₀⟩
  have hcl : GalClosed ED Δ := galClosed_active (quarterU_le_Hgen ED Δ) hΔ.2.2.2.1
  have hds : ED.d s₀ ≠ 0 := by rw [hΔ.2.1 s₀ hs₀]; exact one_ne_zero
  -- B4.12 (ii) at `s₀`: PROVED here from `prop:w3-mixed` at `D₀.AF` (`qgap_mix`), as in the circle skeleton
  -- the value at `z = 1` (`distOne_ct` over the quarter's chart trio)
  obtain ⟨sℓ, hGP, horbit⟩ := quarter_graphPtT QM S3 ED hd hΔ hP
  obtain ⟨G₁, hG₁, hsep₁, -⟩ := exists_sepChart_q QM S3.G S3.hG
  obtain ⟨O⟩ := S45.distOne_ct (quarter_chartTrio QM) S3 G₁ hG₁ hsep₁
    (QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM).1 hGP (horbit s₀ hs₀) N hDx
    (LibBundle.puiseuxAtOne m₁ m₂ m₃)
  -- `prop:w3-mixed` at `D₀.AF`: PROVED (`q_mix_of`)
  have hmix : ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
    Dx u (Dx v (Sval (Kbar m₁ m₂ m₃) QM.T D₀.AF.ρ D₀.AF.nv) / Sval (Kbar m₁ m₂ m₃) QM.T D₀.AF.ρ D₀.AF.nv) = 0 :=
    q_mix_of hΔ hDx hs₀ N hC D₀ (fun t ht => conormalUnique_of_chartAt hΔ hs₀ N t ht) O hE
      (fun L hLp hLE hdiv => normEstimateCP_A QM S3 ED hd i₀ hd1 hpol hΔ L hLp hLE 2 hdiv)
  have hlog := logEquations_of hDx D₀.AF hds D₀.S_ne D₀.logEq D₀.submersive
  have hii : ∀ Y, PolyKernelField QM.T Y →
    ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃ :=
    eigenform_field_ii_of hDx s₀ (alphaLog (Kbar m₁ m₂ m₃) QM.T D₀.AF.nv)
    (fun j b => alpha_algebraic_of hDx D₀.AF D₀.S_ne hlog.2.1 hmix j b)
    (fun Y hY j => hlog.2.2.2 j _ (toBar_mem_kerF hY))
    (fun Y hY => integral_lam ED hY hds)
  -- the quarter one-pole grid in the shifted form (`OnePoleGridK`; the old `OnePoleGrid` hole is false at the
  -- the producer (`onePoleGridK_of_inputs`) from QSectionPoleK (split, : (i) `QSectionNonGxK`, (ii)
  -- `QSectionPoleOfNonGxK`, glued by `qSectionPoleK_of` with `quarterPolarB`) and `QPerBranchK`; named
  -- `hPole`, `hBr` here because `hP` is already the polar orbit above
  -- piece (i): PROVED (`QNonGx.lean` off the full orbits, `QUnivGlue.lean` at them: `qSectionNonGxK_proof`)
  have hNonGx : Sep.QSectionNonGxK := CirclePlan.Assemble.QNG.qSectionNonGxK_proof
  -- piece (ii): `qSectionPoleOfNonGxK_of` (QPoleII.lean) with `qNoPoleSumsK` (QNoPole.lean): PROVED
  have hNoPole : Sep.QNoPoleSumsK := Sep.qNoPoleSumsK
  have hPoleNG : Sep.QSectionPoleOfNonGxK := Sep.qSectionPoleOfNonGxK_of hNoPole
  have hPole : Sep.QSectionPoleK := Sep.qSectionPoleK_of hNonGx hPoleNG _root_.S3.QP.quarterPolarB
  have hBr : Sep.QPerBranchK := Sep.qPerBranchK
  have qgap_onePoleK : Sep.OnePoleGridK ED s₀ :=
    Sep.onePoleGridK_of_inputs hPole hBr QM S3 ED hd i₀ hd1 hpol hΔ hs₀ hii
  -- the power root (`exists_pinnedRoot_K`, generic)
  obtain ⟨w₀, hw₀E, hw₀, -⟩ := Sep.exists_pinnedRoot_K hΔ.1 hcl hs₀ hds hii qgap_onePoleK
  -- the root pin: PROVED (`quarter_rootPin`)
  have hpinE : ∃ (G : FocalChart m₁ m₂ m₃) (j : ℕ),
    RootAtChart G D₀.AF (algebraMap ℂ (Kbar m₁ m₂ m₃) (zetaPow Δ.card j) * w₀) :=
    quarter_rootPin QM S3 ED hd hΔ hP hs₀ N hDx hC D₀.AF hw₀
  obtain ⟨G, j, hpin⟩ := hpinE
  set w := algebraMap ℂ (Kbar m₁ m₂ m₃) (zetaPow Δ.card j) * w₀ with hwdef
  have hw : w ^ Δ.card = polyBar (MvPolynomial.X none) := rotRoot_pow hdc hw₀ j
  have hwE : w ∈ eigenField ED s₀ := by
    refine mul_mem ?_ hw₀E
    rw [IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)]
    exact IntermediateField.algebraMap_mem _ _
  -- the stabilizer (generic `stab_of_root`)
  have hstab := stab_of_root hΔ.1 hcl hs₀ hds hw hwE
  -- the value at `w = 1` (`chartAtOne_of_rootAtChart`, generic)
  have hone : ChartAtOne D₀.AF w := chartAtOne_of_rootAtChart (quarter_pos QM) hpin
  -- the factors `F_i` (B6, B5b; target form: the vanishing irreducible factor)
  -- the factors: PROVED (`quarter_graphPoint` (B6 + Y1) and `exists_sepFactor_at_point`;
  -- `F_i` := an irreducible factor of `f_i(w^{|Δ|}, x)` vanishing at the graph point)
  have hFE : ∃ F : Fin 3 → Pwx m₁ m₂ m₃, ∀ i, TP.IsSepFactor S3 D₀.AF w Δ.card i (F i) := by
    have h : ∀ i, ∃ p, TP.IsSepFactor S3 D₀.AF w Δ.card i p := fun i => by
      obtain ⟨y, hy, hY1⟩ := quarter_graphPoint QM S3 ED hd hΔ hP hs₀ N hDx hC D₀.AF D₀.S_ne hlog.2.1 D₀.submersive i
      obtain ⟨p, hp, -⟩ := exists_sepFactor_at_point hDx D₀.AF i hdc hw hy (hY1 w Δ.card hw)
      exact ⟨p, hp⟩
    choose F hF using h
    exact ⟨F, hF⟩
  obtain ⟨F, hF⟩ := hFE
  -- the row: multiplicity one of the `F_l` in every lowest-terms `Num` of `S_*`
  have hmult : ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 →
      Sval (Kbar m₁ m₂ m₃) QM.T D₀.AF.ρ D₀.AF.nv * evw w Den = evw w Num →
      (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) → ∃ Num₁, Num = (∏ l, F l) * Num₁ ∧ ∀ l, ¬ F l ∣ Num₁ :=
    gapMult_trio ⟨hDx, D₀.S_ne, hlog.2.1, D₀.submersive⟩ hdc hw hmix (fun i =>
      (quarter_graphPoint QM S3 ED hd hΔ hP hs₀ N hDx hC D₀.AF D₀.S_ne hlog.2.1 D₀.submersive i).imp
        fun _ h => h.1) F hF
  -- the row `u_l ∣ F_l(1, x)`
  let inp : QSepInputsNC QM S3 ED Δ Dx := ⟨s₀, hs₀, D₀.AF, D₀.S_ne, hlog.2.1, hlog.2.2.1, hlog.2.2.2, hU,
    D₀.submersive, w, hw, hstab, hone, F, hF, hmult⟩
  -- the row `u_l ∣ F_l(1, x)`: PROVED (`q_graph_of`, from `inp`, so via `hmult`)
  have hgraph : ∀ l, Circle.uPoly l ∣ atOne (F l) := fun l => q_graph_of hΔ hDx inp hE l
  -- the polar-orbit suppliers (as in `graphCoverAt_polar`)
  have hA := q_tangentGraph_polar hΔ hP fun S3' _ _ =>
    quarterSeed_proved gpt_branchValExists QM (quarter_twoK_lt_rank QM) S3' ED hd
  have hL := _root_.S3.q_activeGraphInput_proof QM S3 ED _ (quarterActiveGraphVanishPD QM S3 ED _ hd hΔ hP)
  have hW : QNormCount1 QM S3 ED Δ := fun L hLp hLE hdiv => normEstimateCP_A QM S3 ED hd i₀ hd1 hpol hΔ L hLp hLE 1 hdiv
  -- absolute irreducibility of the separation factors: PROVED (`absF_of_pre`: graph point → generic point →
  -- rational parametrization of a list → `F_l(T^n, x)` irreducible)
  have habs : ∀ l, QE2.AbsF (F l) := fun l =>
    absF_of_pre QM S3 ED hd hΔ hP hDx inp.toPre N hC l (hF l).1
      (onlyList_of_dvd_cover hdc (S3.hf l).2.1.ne_zero (S3.hf l).1.1 (hF l).2.1)
  exact ⟨Dx, hDx, inp.toPre, ⟨q_sepExtraIn_NC hd hΔ hDx hP hA hL hE hW inp hgraph⟩, habs⟩

/-- **skeleton of `qCoverAbs`**: `CoverItemAbs` for the cover built from `qSepPre_skelP`'s separation data, whose factors
ARE the separation factors (`scalarT_of_pre_atF`, `coverP_at`); open inputs only `qSepPre_skelP`'s, among them
`qgap_abs` -/
theorem qCoverAbs_skel : QE2.CoverItemAbs := by
  intro hQU m₁ m₂ m₃ QM S3
  obtain ⟨ED₀⟩ := exists_eigenData QM.T
  obtain ⟨i₀, hd1, hpol, hact, -⟩ := QC2.quarter_orbit_explicit QD.quarterTangency _root_.S3.QP.quarterPolar
    response_A (BQB.quarterMultOne_of_response response_A) QM S3 (pruneED ED₀) (pruneED_d ED₀)
  obtain ⟨Dx, hDx, pre, ⟨ex⟩, habs⟩ := qSepPre_skelP QM S3 (pruneED ED₀) (pruneED_d ED₀) i₀ hd1 hpol hact
  obtain ⟨q, hqF⟩ := BQC.scalarT_of_pre_atF hact hDx pre ex
  obtain ⟨qc, hqcF⟩ := BQC.coverP_at normEstimateCP_A response_A QD.quarterTangentEPD_proved QM S3 (pruneED ED₀)
    (pruneED_d ED₀) i₀ hd1 hpol hact q
  have h₁ : 0 < m₁ := lt_of_lt_of_le (by norm_num) QM.counts.1
  have h₂ : 0 < m₂ := lt_of_lt_of_le (by norm_num) QM.counts.2.1
  have h₃ : 0 < m₃ := lt_of_lt_of_le (by norm_num) QM.counts.2.2
  -- QB's `quarter_cover'` body, with the factor `qc.cd.F l` named
  refine ⟨qc.cd.d, qc.cd.hd, fun l => ?_⟩
  obtain ⟨c, hc, h7⟩ := cover_norm qc.cd.hd (S3.hf l).2.1 (qc.cd.F_irr l) (qc.cd.F_dvd l) (qc.cd.F_conj l)
  have hAbs : QE2.AbsF (qc.cd.F l) := by rw [hqcF, hqF]; exact habs l
  refine ⟨qc.cd.F l, hAbs, qc.cd.F_list l, qc.cd.F_irr l, qc.cd.F_prim l, qc.cd.F_hom l, ⟨c, 0, 0, hc, ?_⟩,
    width_of_norm QM.T qc.cd.hd (S3.hf l).2.1.ne_zero (qc.cd.F_irr l).ne_zero hc h7, qc.eq6 h₁ h₂ h₃ l⟩
  simp only [pow_zero, one_mul, mul_one]
  exact h7

end CirclePlan.Assemble
