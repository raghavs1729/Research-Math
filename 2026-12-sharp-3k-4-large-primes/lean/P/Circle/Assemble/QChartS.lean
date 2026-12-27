import P.S45.CIPtLines
import P.QD.QChartHProof

/-!
# Circle/Assemble/QChartS — the quarter chart inputs with no open (A4) input

`chartInputs_trioS`: `chartInputs_trio` (S45/CITrio.lean) with its `key` from the chart input's
`chartActive_of_omegaPtS` (the lines `OrbitLinesGen` from a first trio cover's chart, `PtLn.orbitLinesGen_of_chartOpen`)
and the scalar clause from `planePtTrioS` in place of the input `PlanePtTrio`: the proof of the chart input's
`chartInputs_circle_S`, over a chart trio. `quarterChartInputAt_S`: `quarterChartInputAt_of` with
`chartInputs_trioS`, no `PlanePtTrio` argument.
-/

noncomputable section

namespace CirclePlan.Assemble

open Circle Circle.S45 Circle.QD MvPolynomial

variable {m₁ m₂ m₃ : ℕ}

set_option maxHeartbeats 1600000 in
/-- **the chart inputs at the distinguished eigenform over a chart trio, with no open (A4) input** -/
theorem chartInputs_trioS {T : Trio m₁ m₂ m₃} (hT : ChartTrio T) (S3d : S3Data T) (hb4 : bDs T = bEs T)
    (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (hA5 : ∀ s ∈ Δ, Iso3.OrbitFieldsPt ED s)
    (hd1 : ∀ s ∈ Δ, ED.d s = 1)
    (horb : ED.IsOrbit ↑Δ)
    (hsubΔ : ∀ s', _root_.S3.O15.GraphPolar T S3d.Rsp ED s' → _root_.S3.O15.orbitSet ED s' ⊆ ↑Δ)
    {sℓ : Fin ED.n} (hℓ : sℓ ∈ Δ) :
    ∃ N : DistNormal ED sℓ, DistConst ED Dx sℓ ∧ DistLog N Dx ∧ DistSub N Dx := by
  classical
  -- the lines on `Δ`, from the chart of a first trio cover
  obtain ⟨C₀⟩ := exists_coverSpecT hT S3d hb4 ED hd Dx hDx (fun _ _ => 1) (fun _ _ => one_ne_zero)
  have hL₀ : Iso3.OrbitLinesGen ED C₀.sℓ' :=
    PtLn.orbitLinesGen_of_chartOpen ED hd C₀.sℓ' (fun s hs => hd1 s (hsubΔ _ C₀.hP hs)) C₀.C
      (fun t v h => h.1.1)
  have hℓ₀ : C₀.sℓ' ∈ Δ := hsubΔ _ C₀.hP (_root_.S3.O15.mem_orbitSet_self ED C₀.sℓ')
  have hLΔ : ∀ s ∈ Δ, Iso3.OrbitLinesGen ED s := by
    intro s hs
    have e := orbitSet_eq_of_mem (horb.2 C₀.sℓ' hℓ₀ s hs)
    unfold Iso3.OrbitLinesGen
    rw [e]
    exact hL₀
  have key : ∀ (G : FocalChart m₁ m₂ m₃) (s : Fin ED.n), ∃ c : MvPolynomial (ZX m₁ m₂ m₃) ℂ, c ≠ 0 ∧
      (s ∈ Δ → ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G T t v ρ vs A),
        PtFacts G T t v ρ → G.Pt t v → ∀ Ω : Set (Fin 3 → ℂ), IsOpen Ω → Ω.Nonempty →
        (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F c (Iso3.rot θ a)) →
        (∀ a ∈ Ω, ∀ Lam, S3.G16.BranchVal ED (Iso3.chartPt G T t v vs a) Lam →
          ∀ s' ∈ _root_.S3.O15.orbitSet ED s, ∀ μ ψ, Iso3.PairForm F a μ ψ (Lam s') →
            ∀ u ∈ F.chartTri.JointSp a μ ψ, F.chartTri.Aa a u = μ • u) →
        (∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt G T t v vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED s, ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt T t (h₀ + β • Iso3.wOf vs a) i = β) →
        ChartActive F) := by
    intro G s
    by_cases h : s ∈ Δ
    · obtain ⟨c, hc, H⟩ := chartActive_of_omegaPtS ED s (hA5 s h) (hLΔ s h) G
      exact ⟨c, hc, fun _ => H⟩
    · exact ⟨1, one_ne_zero, fun h' => absurd h' h⟩
  choose cZ hcZ hact using key
  obtain ⟨C⟩ := exists_coverSpecT hT S3d hb4 ED hd Dx hDx cZ hcZ
  set CC := C.C.toCover (fun t v h => h.1.1) C.hV C.hKW with hCC
  have hsℓ : C.sℓ' ∈ Δ := hsubΔ _ C.hP (_root_.S3.O15.mem_orbitSet_self ED C.sℓ')
  have hAct : ∀ p ∈ C.Sp.V, ∃ (ρ' : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (CF : ChartTriFacts C.G T (CC.tt p) (CC.vv p) ρ' vs A),
      ChartActive CF := by
    intro p hp
    obtain ⟨ρ, vs, A, PF, F, Ω, hΩ, hne, hgood, hin, hgr⟩ := actCover_trio T S3d ED cZ hcZ Dx C p hp
    have hPt := C.C.hPt p (C.hV hp)
    refine ⟨ρ, vs, A, F, hact C.G C.sℓ' hsℓ _ _ ρ vs A F PF hPt Ω hΩ hne hgood (fun a ha => ?_) hgr⟩
    have hA : Iso3.GoodA F (cZ C.G C.sℓ') a := by
      have h := hgood a ha 0 (by simp)
      rwa [Iso3.rot_zero] at h
    exact planePtTrioS T hT ED C.sℓ' (fun s hs => hd1 s (hsubΔ _ C.hP hs)) C.Sp C.D C.G
      _ _ ρ vs A PF F a (Iso3.goodPt_of_goodA F PF hPt hA) (hin a ha) (hgr a ha)
  have HC := HC_of_cover_active C.Sp C.D.rt C.D.b C.D.hb C.s₀ C.J CC (fun p hp => C.C.hwK p (C.hV hp))
    (fun p hp => C.C.hker p (C.hV hp)) hAct
  have h₀ := chartInputs_of_spec C.Sp C.hcl C.hSD C.e C.he C.D.rt C.D.b C.D.hb C.D.hbK C.D.hbsp C.D.hzi C.s₀ C.hci
    (HN_of_cover C.Sp (C.D.b C.s₀) (C.D.hb C.s₀) CC) C.HSub C.HLog HC
  exact chartInputs_conj hDx horb (hsubΔ _ C.hP C.hs₀) hℓ h₀

/-- **the quarter chart inputs at one active orbit, with no open input** (`quarterChartInputAt_of` with
`chartInputs_trioS`) -/
theorem quarterChartInputAt_S (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ)
    (hpol : _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ)) :
    QuarterChartInputAt QM S3 ED Δ := by
  obtain ⟨s₀, hs₀⟩ := hΔ.1.1
  obtain ⟨Dx₀, hDx₀⟩ := Circle.S45.exists_pdExt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  have hsubΔ : ∀ s', _root_.S3.O15.GraphPolar QM.T S3.Rsp ED s' → _root_.S3.O15.orbitSet ED s' ⊆ ↑Δ :=
    fun s' hG => by rw [q_active_eq_orbit hΔ hpol hG, _root_.S3.O15.coe_orbitFinset]
  obtain ⟨N, hC, hL, hS⟩ := chartInputs_trioS (quarter_chartTrio QM) S3 (QA.quarter_bD_eq_bE_final QM) ED hd Dx₀
    hDx₀ (orbitFields_of_qActive hd hΔ) hΔ.2.1 hΔ.1 hsubΔ hs₀
  refine ⟨s₀, hs₀, N, fun Dx hDx => ?_⟩
  obtain rfl := pdExt_unique hDx₀ hDx
  exact ⟨hC, hL, hS⟩

end CirclePlan.Assemble

#print axioms CirclePlan.Assemble.quarterChartInputAt_S
