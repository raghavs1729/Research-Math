import P.Circle.Assemble.Claim4
import P.Fuchs.UnitaryTest
import P.S45.SepA
import P.S45.SepPolar
import P.S45.NormGridPlane
import P.S3.Orbit15PosL
import P.S3.Orbit15DegreeProved
import P.S3.Polar7Final
import P.S3.PolarBOrbit
import P.S3.OutputsSpec
import P.S45.TanGraphFieldFinal
import P.S3.Chart2Sep
import P.S45.Iso3PtBranch

/-!
# Circle/Assemble/CircleGlue — assembly glue for Theorem A (round 21)

Nothing new is proved here; each item threads argument' theorems.

* `polar_A : S3.O15.PolarInput` — `PolarGap` from `S3.F7.polarGap_of_scalarTest`, `PolarAllGap` from the polar argument's
  `S3.PB.polarAllGap_of`, both from `MM.T.ScalarTest` (`scalarTest_of`, this folder, from claim (1)).
* `step4O1_of` — `NG.Step4O1` is `Step4O'` ∧ `Step4One` in one gap frame (the grid argument STATE: "the glue is one
  line but is not written here").
* `normGrid_at` — the grid input of the corrected B4.8 at one orbit with all `d ≥ 1` and the band bound, from
  `planeSection_of`, `normLine_of_steps`, `step4P_of_chart` with the steps proved by the algebraic branch
  (`step3_of`, `step4B_of`, `step4One_of`, `coeffPolyInput`), the degree argument (`step4O'_of_roots`, `dgRoots_of`,
  `C5.ordBound_of`), the spectral argument (`chartIdent`) and `polar_A`.
* `polarE_at` — `polarE_of_gap` (body copied) at an `IsPositiveActiveL` orbit, whose band bound lets
  `PolarGap` apply; `PolarAt → PolarIIAt` is the projection named in `P/S45/SepPolar.lean` l.16.
* `graph_A`, `tangentGraph_at` — B3.16 (`S3.G16.graphInput_proof`) and B4.7 (a) at an `IsPositiveActiveL`
  orbit: `tangentGraphInput_fieldL` body (B3.16 at points: `graphPtInput_proved` with the kernel isomorphism's
  `branchValExists`, `stripTheorem_holds`, claim (1)), run at the separated chart with the same graph
  (`S3.CZ.exists_sepChart`, needs `bDs ≤ bEs`); `TangentGraphInput` sees the chart only through its graph points.
* `cover_at` — `cover_field_pre` (bodies of `width_lt_of_sepBQ`, `cover_field_grid`, `cover_field`) at one orbit,
  with the grid fact and `PolarE` given there.
-/

noncomputable section

namespace CirclePlan.Assemble

open Circle Circle.S45

variable {m₁ m₂ m₃ : ℕ}

/-- **B3.14 in the source's form**, proved: from the scalar test at the generic point (claim (1)) -/
theorem polar_A : _root_.S3.O15.PolarInput := fun MM S3 => by
  have hm := MM.counts
  have hsc : MM.T.ScalarTest :=
    scalarTest_of MM.T (by omega) (by omega) (by omega) (claim1_proof Fuchs.unitaryRankBound MM)
  exact ⟨_root_.S3.F7.polarGap_of_scalarTest MM S3 hsc, _root_.S3.PB.polarAllGap_of MM S3 hsc S3.Rsp⟩

/-- input (O) of the outputs, proved (outputs `S3.Out.outputsHyp_exists`) -/
theorem outputs_A {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) :
    ∃ L, 2 * m₃ + 1 ≤ L ∧ _root_.S3.Orb.OutputsHyp MM S3 L :=
  _root_.S3.Out.outputsHyp_exists MM S3

/-- `NG.Step4O1` from `Step4O'` and `Step4One` -/
theorem step4O1_of {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (h1 : _root_.S3.O15.Step4O' MM S3 ED) (h2 : _root_.S3.O15.Step4One MM S3 ED) : NG.Step4O1 MM S3 ED := by
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₁, h₁⟩ := h1 dF L q₀ hq hL η hη
  obtain ⟨Q₂, h₂⟩ := h2 dF L q₀ hq hL η hη
  refine ⟨max Q₁ Q₂, fun Q _ hQ hA hI k hk hg hne => ?_⟩
  intro s j hj1 hjn c hc sec hsec
  exact ⟨fun u hu1 hu => h₁ Q (le_trans (le_max_left _ _) hQ) hA hI k hk hg hne s j hj1 hjn c hc sec hsec u hu hu1,
    h₂ Q (le_trans (le_max_right _ _) hQ) hA hI k hk hg hne s j hj1 hjn c hc sec hsec⟩

/-- the two `IsPositiveActiveL` (the and the grid argument's) have the same body -/
theorem posL_NG {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T} {Δ : Finset (Fin ED.n)}
    (h : _root_.S3.O15.IsPositiveActiveL MM S3 ED Δ) : NG.IsPositiveActiveL MM S3 ED Δ := h

/-- **the grid input of the corrected B4.8 at one orbit** (all `d ≥ 1`, band bound) -/
theorem normGrid_at {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hd1 : ∀ s, 1 ≤ ED.d s) (hΔL : _root_.S3.O15.IsPositiveActiveL MM S3 ED Δ)
    (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k : ℕ) :
    ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L k ε κ Q := by
  have h1 : _root_.S3.O15.CoeffPolyInput := _root_.S3.O15.AlgB.coeffPolyInput
  have h3 := _root_.S3.O15.AlgB.step3_of MM S3 ED hd1
  exact NG.normGrid_of_planeSection hd1 (posL_NG hΔL) (NG.planeSection_of h1)
    (NG.normLine_of_steps h1 h3 (_root_.S3.O15.AlgB.step4B_of MM S3 ED hd1)
      (step4O1_of (_root_.S3.O15.step4O'_of_roots h3 (_root_.S3.O15.dgRoots_of MM S3))
        (_root_.S3.O15.AlgB.step4One_of MM S3 ED hd1))
      (fun hd => NG.step4P_of_chart h3 (_root_.S3.F7.chartIdent MM S3) (polar_A MM S3).1 (polar_A MM S3).2 hd)
      (_root_.S3.O15.C5.ordBound_of MM S3 ED hd1)) L k

/-- **`PolarE` at an orbit with the band bound** (`polarE_of_gap`, body copied, with `PolarGap`) -/
theorem polarE_at {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hΔL : _root_.S3.O15.IsPositiveActiveL MM S3 ED Δ) : PolarE MM S3 ED Δ := by
  obtain ⟨dF, L, q₀, Q₀, η, hL, hη, hq₀, -, -, hQ⟩ := hΔL
  obtain ⟨D, hD, hDQ⟩ := _root_.S3.exists_denom MM
  obtain ⟨Q₁, hQ₁⟩ := (polar_A MM S3).1 dF L q₀ hq₀ hL η hη
  set Q := q₀ * D * (Q₀ + Q₁ + 1)
  have hQpos : 0 < Q := Nat.mul_pos (Nat.mul_pos hq₀ hD) (Nat.succ_pos _)
  haveI : NeZero Q := ⟨hQpos.ne'⟩
  have hle : Q₀ + Q₁ + 1 ≤ Q := Nat.le_mul_of_pos_left _ (Nat.mul_pos hq₀ hD)
  have hadm : Admissible q₀ Q := ⟨hQpos, ⟨D * (Q₀ + Q₁ + 1), by simp only [Q]; ring⟩⟩
  obtain ⟨k, hk, hgapk, hne, hH, hact, -⟩ := hQ Q (by omega) hadm
  obtain ⟨_, Y', hY', g, hg, hs, _⟩ := hQ₁ Q (by omega) hadm (hDQ Q ⟨q₀ * (Q₀ + Q₁ + 1), by simp only [Q]; ring⟩)
    k hk hgapk hne
  exact Sep.polarE_of_II ⟨_, ⟨dF, L, q₀, Q, k, η, inferInstance, hη, hq₀, hadm, hk, rfl, hgapk, hne, hH, hact⟩,
    ⟨Y', hY', g, hg, hs⟩⟩

/-- **B3.16**, proved (`S3.G16.graphInput_proof`) -/
theorem graph_A : _root_.S3.O15.GraphInput := _root_.S3.G16.graphInput_proof Fuchs.unitaryRankBound

/-- `branchValExists` in the quantified form -/
theorem branchVal_A : _root_.S3.GPt.BranchValExists := fun _ ED => Circle.S45.Iso3.branchValExists ED

/-- **B4.7 (a) at an orbit with the band bound**, given claim (4) (for the separated chart) -/
theorem tangentGraph_at {MM : MatchedMinimum m₁ m₂ m₃} (h4 : bDs MM.T ≤ bEs MM.T) {S3 : S3Data MM.T}
    {ED : EigenData MM.T} {Δ : Finset (Fin ED.n)} (hΔL : _root_.S3.O15.IsPositiveActiveL MM S3 ED Δ) :
    TangentGraphInput MM S3 ED Δ := by
  obtain ⟨G', hG', hsep, -, -, -, -, hgp⟩ := _root_.S3.CZ.exists_sepChart MM h4 S3.G S3.hG
  let S3' : S3Data MM.T := ⟨S3.Rsp, S3.hR, G', hG', S3.f, by rw [hgp]; exact S3.hf⟩
  have hU : UnitaryRankBound := Fuchs.unitaryRankBound
  have hc1 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), twoR MM.T = twoK MM.T + 2 :=
    fun MM => (claim1_proof hU MM).1
  have hlt : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), twoK MM.T < (omegaGen MM.T).rank := fun MM => by
    show twoK MM.T < twoR MM.T
    have := hc1 MM
    omega
  have h' : TangentGraphInput MM S3' ED Δ := by
    have hΔ : TG.IsPositiveActiveL MM S3' ED Δ := hΔL
    have hΔd : ∀ s ∈ Δ, 1 ≤ ED.d s := by
      obtain ⟨-, -, -, -, -, -, -, -, -, hd, -⟩ := hΔ
      exact fun s hs => by rw [hd s hs]
    have hΔ' := TG.positiveL_restrict hΔ
    have hd' := TG.restrictPos_d ED
    obtain ⟨sℓ, hsℓ⟩ := graph_A MM S3' (TG.restrictPos ED) hd'
    intro D hD hp hx ht
    exact TG.tangentGraph_of_graphPtAt hd' hΔ'.pos
      (TG.graphPtAt_of_posActiveL (polar_A MM S3').1 hsℓ
        (_root_.S3.GPt.graphPtInput_proved hU stripTheorem_holds branchVal_A hlt MM S3' (TG.restrictPos ED) hd' sℓ hsℓ)
        hΔ')
      (hc1 MM) hsep D hD hp hx ((TG.tangent_restrict ED hΔd D).2 ht)
  intro D hD hp hx ht
  obtain ⟨pt, hpt, hne⟩ := h' D hD hp hx ht
  exact ⟨pt, hgp ▸ hpt, hne⟩

/-- `width_lt_of_sepBQ` with the grid fact for `k = 1` given at this orbit -/
theorem width_lt_of_sepBQ_at {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    {ED : EigenData MM.T} {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3 ED Δ)
    (hG : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L 1 ε κ Q)
    (hE : TangentEInput MM S3 ED Δ) {d : ℕ} (hd : 0 < d) {A' B : Pwx m₁ m₂ m₃}
    (sb : SepBQ MM S3 ED Δ d A' B) : width MM.T d sb.𝒟 < MM.T.A.mass := by
  have hN := isNormOf_normDown hd sb.𝒟
  have hΛ := hN.ne_zero hd sb.𝒟_ne
  have hLE : MvPolynomial.aeval genE (atOne (normDown d sb.𝒟)) ≠ 0 := aeval_genE_atOne_ne hΛ fun p hp hpd =>
    hE p hp (prim_of_dvd_prim sb.prim hpd) (involvesX_of_dvd_prim hp sb.prim hpd) (sb.tangent p hp hpd)
  have h := normCount_of_fields MM S3 ED Δ hΔ (normDown d sb.𝒟) sb.prim hLE 1 (Or.inl rfl) sb.div (hG _)
  rw [width_of_isNormOf MM.T hd sb.𝒟_ne hN]
  simpa using h

/-- **the cover data at one orbit** (`cover_field_pre` at one orbit, grid fact and `PolarE` given there) -/
theorem cover_at {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3 ED Δ)
    (hG : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L 1 ε κ Q)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ) (hP : PolarE MM S3 ED Δ)
    (hC : ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
        (pre : Sep.SepCoverPre MM S3 ED Δ Dx), Nonempty (Sep.SepExtraIn (pre.toIn hDx))) :
    Nonempty (S45.CoverData MM.T MM.T.A.mass S3.f) := by
  obtain ⟨Dx, hDx, pre, ⟨ex⟩⟩ := hC
  obtain ⟨ss, ⟨sb⟩⟩ := Sep.cover_hyp_of_cover hΔ hDx (pre.toIn hDx) ex
  have hE := tangentE_of MM S3 ED Δ hΔ hA hL hP
  obtain ⟨ss', hW⟩ : CoverSourceAt MM S3 ED Δ := ⟨ss.toSource fun l => (S3.hf l).2.2.1,
      ⟨sb.𝒟, sb.𝒟_ne, sb.𝒟_fac, width_lt_of_sepBQ_at hΔ hG hE ss.hd sb⟩⟩
  exact (ss'.toScalarData (s3_hf S3)).coverData_lt hW

end CirclePlan.Assemble
