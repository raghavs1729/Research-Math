import P.Circle.Assemble.CircleHyps
import P.Claim4.CountFinal
import P.S3.BQGraphJoin
import P.S3.GraphPtSeedProved
import P.S3.GraphPtContC
import P.S3.Chart0Main
import P.S3.Mult17GChart
import P.Circle.Assemble.Normalize
import P.Circle.Assemble.EigenData
import P.Reduction.Final
import P.Fuchs.UnitaryTest
import P.S3.ProjEqProof
import P.S3.SpecOne
import P.S45.Lower
import P.S5.S5eMain
import P.LibBundle.SaturatedS5
import P.LibBundle.LTensorS5
import P.Circle.Assemble.Prune
import P.Mono.SimpleInput
import P.S45.AlgBranchHol
import P.S45.AlgBranchGauss
import P.S3.Orbit15DegreeProved
import P.Circle.Assemble.CircleGlue

/-!
# Circle/Assemble/CircleMain — Theorem A from the open statements

The proved steps of Theorem A; `lower_width_A` and `circle_of : CircleOpenHyps → CirclePlan.CircleTheorem` are in
`CircleFinal.lean` (after `sepPre_at`). Everything else on the path is proved: section 1
(reduction to a matched minimum), the unitary rank bound, claims (1)-(3), the line response, the focal graph and
its product structure, the projected equations given claim (4), the existence of the eigenform data, the reduction
of the lower width to the cover data, the widths and roots of section 5.
-/

noncomputable section

namespace CirclePlan.Assemble

open Circle

/-- **claim (4)** for every matched minimum, proved: `claim4_of_leaf` from claim (1), the leaf facts and the
scalar test (`Claim4.lean`) -/
theorem claim4_A {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) : bDs MM.T = bEs MM.T := by
  have hc1 := claim1_proof Fuchs.unitaryRankBound MM
  have hm := MM.counts
  exact (claim4Stmt_iff MM.T).1 (claim4_of_leaf MM hc1
    (leafFacts_of MM.T (by omega) (by omega) (by omega) (Fuchs.unitaryRankBound MM))
    (scalarTest_of MM.T (by omega) (by omega) (by omega) hc1))

/-- `RootAll` at every graph eigenform, proved: the seed (`rootSeedB_proved`, with the branch values and the spectral argument's
chart near zero) and continuation (`rootAll_of_rootSeedB`) -/
theorem rootAll_A : _root_.S3.M17.RootAllInput := fun MM S3 ED hd sℓ hG =>
  _root_.S3.GPt.rootAll_of_rootSeedB Circle.S45.AlgBranch.holFDeriv MM S3 ED sℓ
    (_root_.S3.GPt.rootSeedB_proved Circle.S45.AlgBranch.holFDeriv Fuchs.unitaryRankBound stripTheorem_holds branchVal_A
      MM S3 ED hd (by have := (claim1_proof Fuchs.unitaryRankBound MM).1; show twoK MM.T < twoR MM.T; omega) sℓ hG
      fun _ hG' _ => _root_.S3.CZ.chartNearZero_of (_root_.S3.nonempty3_of_MM MM) hG')

/-- **B3.17(b), B3.18 pointwise** (`GraphPointwise`), proved: `graphPointwise_of_rootAll` -/
theorem graphPointwise_A : _root_.S3.M17.GraphPointwise :=
  _root_.S3.M17.graphPointwise_of_rootAll Circle.S45.AlgBranch.holFDeriv Circle.S45.AlgBranch.gaussLinearFibre
    Fuchs.unitaryRankBound stripTheorem_holds (fun MM => claim4_A MM) rootAll_A

/-- **the input of the graph step of B4.7 (b) at an orbit with the band bound** (all `d ≥ 1`): the orbit is that of the
graph eigenform (`TG.orbit_subset_of_posActiveAt` with B3.14's `PolarGap`, as `q_active_eq_orbit`), where the multiplicity argument's
`activeGraphVanish_of_rootAll_tan` gives the vanishing from `RootAll` (`rootAll_A`) and claim (4) -/
theorem activeVanish_at {m₁ m₂ m₃ : ℕ} {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hd : ∀ s, 1 ≤ ED.d s) (hΔL : _root_.S3.O15.IsPositiveActiveL MM S3 ED Δ) :
    _root_.S3.ActiveGraphVanish MM S3 ED Δ := by
  obtain ⟨sℓ, hG⟩ := _root_.S3.G16.graphPolar_exists MM.T (_root_.S3.nonempty3_of_MM MM) (Fuchs.unitaryRankBound MM)
    S3.Rsp S3.hR ED
  obtain ⟨dF, L, q₀, Q₀, η, hL, h⟩ := hΔL
  have hsub : _root_.S3.O15.orbitSet ED sℓ ⊆ ↑Δ :=
    S45.TG.orbit_subset_of_posActiveAt (polar_A MM S3).1 hG hL h
  have hℓ : sℓ ∈ Δ := hsub (_root_.S3.O15.mem_orbitSet_self ED sℓ)
  have hΔ : Δ = _root_.S3.O15.orbitFinset ED sℓ := by
    ext s
    rw [← Finset.mem_coe, ← Finset.mem_coe, _root_.S3.O15.coe_orbitFinset]
    exact ⟨fun hs => h.2.2.1.2 sℓ hℓ s hs, fun hs => hsub hs⟩
  subst hΔ
  exact _root_.S3.M17.activeGraphVanish_of_rootAll_tan Circle.S45.AlgBranch.holFDeriv Fuchs.unitaryRankBound
    stripTheorem_holds (claim4_A MM) hd (rootAll_A MM S3 ED hd sℓ hG)

/-- the sections input of the orbit chain (`sectionsInput_of`, `inputsGeneric_of`) -/
theorem sections_A (_H : CircleOpenHyps) : _root_.S3.Orb.SectionsInput :=
  _root_.S3.Orb.sectionsInput_of fun MM S => by
    obtain ⟨L, hL, h⟩ := outputs_A MM S
    exact ⟨L, hL, h, _root_.S3.Orb.inputsGeneric_of MM S L hL⟩

/-- B3.10 for all eigen-data (`projEq_on_kernel_of` with the tangency and the maximal rank) -/
theorem projEq_A (_H : CircleOpenHyps) : _root_.S3.Orb.ProjEqInput := fun MM S ED =>
  _root_.S3.projEq_on_kernel_of MM S.Rsp S.G S.hG S.f (fun l => (S.hf l).1) ED
    (fun l => _root_.S3.tangencyB39_proof Circle.S45.AlgBranch.holFDeriv Circle.S45.AlgBranch.gaussLinearFibre
      Fuchs.unitaryRankBound stripTheorem_holds MM S (claim4_A MM) (claim1_proof Fuchs.unitaryRankBound MM).1 l)
    (fun l _ => _root_.S3.maxRankOn_proof Circle.S45.AlgBranch.holFDeriv Circle.S45.AlgBranch.gaussLinearFibre
      Fuchs.unitaryRankBound stripTheorem_holds MM S (claim4_A MM) l)

/-- B3.11-B3.17, `positivePlane_orbit` corrected (eigenform data with all `d ≥ 1`), from the orbit argument's
`orbit_fieldD` and the reductions -/
theorem orbit_A (H : CircleOpenHyps) {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S : S3Data MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s) : ∃ Δ : Finset (Fin ED.n), IsPositiveActive MM S ED Δ :=
  _root_.S3.O15.orbit_fieldD (sections_A H) (projEq_A H)
    (_root_.S3.O15.activeOrbitInputD_of (sections_A H) polar_A graph_A _root_.S3.O15.degreeInput_proved
      (_root_.S3.M17.multOneDelta_of_pointwise graphPointwise_A)) MM S ED hd

/-- the orbit with the band bound (`orbit_fieldL`, same inputs as `orbit_A`) -/
theorem orbitL_A (H : CircleOpenHyps) {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S : S3Data MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s) :
    ∃ Δ : Finset (Fin ED.n), _root_.S3.O15.IsPositiveActiveL MM S ED Δ :=
  _root_.S3.O15.orbit_fieldL (sections_A H) (projEq_A H)
    (_root_.S3.O15.activeOrbitInputD_of (sections_A H) polar_A graph_A _root_.S3.O15.degreeInput_proved
      (_root_.S3.M17.multOneDelta_of_pointwise graphPointwise_A)) MM S ED hd

/-- every list of a matched minimum is nonempty -/
theorem exists_mem_list {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (i : Fin 3) :
    ∃ a : Idx m₁ m₂ m₃, listOf a = i := by
  obtain ⟨h₁, h₂, h₃, -⟩ := MM.minimal
  exact ⟨_, listOf_rep h₁ h₂ h₃ i⟩

/-- B3.18, `specialization_five`, for the section 3 data: the open half from the multiplicity argument's
`specialization_of_pointwise`, the other half `S3.uPol_dvd_spec` -/
theorem specialization_A (H : CircleOpenHyps) {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (l : Fin 3) : ∃ B : MvPolynomial (Idx m₁ m₂ m₃) ℂ, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B := by
  obtain ⟨h₁, h₂, h₃, -⟩ := MM.minimal
  obtain ⟨B, hB⟩ : uPoly l ∣ atOne (S3.f l) :=
    _root_.S3.uPol_dvd_spec MM.T S3.hG (S3.hf l).1 (listOf_rep h₁ h₂ h₃ l)
  refine ⟨B, hB, ?_⟩
  rintro ⟨C, rfl⟩
  exact _root_.S3.M17.specialization_of_pointwise (fun MM => exists_eigenData MM.T) (sections_A H) (projEq_A H)
    polar_A graph_A _root_.S3.O15.degreeInput_proved graphPointwise_A MM S3 l ⟨C, by rw [hB]; ring⟩

end CirclePlan.Assemble

