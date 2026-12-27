import P.S45.ChartOneFinal
import P.S45.ChartOneKer
import P.S45.ChartOneSpan
import P.S45.ChartOneData

/-!
# S45/ChartOneAll — `DistOne N Dx` from `GraphPt`, `twoR = twoK + 2` and `PuiseuxAtOne`

`distOne_of_graphPt_full`: all chart inputs of block (C) discharged: (A) by `curveKerMax_of`, (B) by
`ptJointSpan_of` with the data of `exists_ptData`, on curves inside generic sub-charts (`PtFactsA ∧ PtFactsB`);
`HomExists`, `PathBranch`, `ResidueBridge` by the branch lemma. Remaining hypotheses: `GraphPt` (B3.16 at points),
`twoR = twoK + 2` (claim (1), B2.4), `PuiseuxAtOne`, and the standing section-3 hypotheses.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

theorem onGenSub_and {G : FocalChart m₁ m₂ m₃} {Φ Ψ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop}
    (h₁ : OnGenSub G Φ) (h₂ : OnGenSub G Ψ) : OnGenSub G fun t v => Φ t v ∧ Ψ t v := by
  obtain ⟨c₁, hc₁, H₁⟩ := h₁
  obtain ⟨c₂, hc₂, H₂⟩ := h₂
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun x hx hxρ => ?_⟩
  rw [map_mul] at hx
  obtain ⟨δ₁, hδ₁, K₁⟩ := H₁ x (left_ne_zero_of_mul hx) hxρ
  obtain ⟨δ₂, hδ₂, K₂⟩ := H₂ x (right_ne_zero_of_mul hx) hxρ
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t v h =>
    ⟨K₁ t v (sub_pt_mono (min_le_left _ _) h), K₂ t v (sub_pt_mono (min_le_right _ _) h)⟩⟩

theorem curveKerMaxG_mono {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {Φ Φ' : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop}
    (h : CurveKerMaxG Φ T G) (hΦ : ∀ t v, Φ' t v → Φ t v) : CurveKerMaxG Φ' T G := by
  obtain ⟨c, hc, H⟩ := h
  exact ⟨c, hc, fun v kc ε₀ hε₀ hkc hcurve hΦc hx => H v kc ε₀ hε₀ hkc hcurve (fun s hs => hΦ _ _ (hΦc s hs)) hx⟩

theorem ptJointSpanG_mono {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {ED : EigenData T} {s₀ : Fin ED.n}
    {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} {hlam : ∀ s a, lamC ED s a ∈ specAlg f} {r : ℕ}
    {b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃} {hb : ∀ j a, b j a ∈ specAlg f}
    {Φ Φ' : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop}
    (h : PtJointSpanG Φ T G ED s₀ f hlam b hb) (hΦ : ∀ t v, Φ' t v → Φ t v) :
    PtJointSpanG Φ' T G ED s₀ f hlam b hb := by
  obtain ⟨c, hc, H⟩ := h
  exact ⟨c, hc, fun t v w hPt hΦt => H t v w hPt (hΦ _ _ hΦt)⟩

/-- `PtFacts` on generic sub-charts (`S3.normalMaps_generic`) -/
theorem onGenSub_ptFactsB (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l) :
    OnGenSub G (PtFactsB MM.T G) := by
  obtain ⟨c, hc, H⟩ := S3.normalMaps_generic hHol hU hstrip MM Rsp G hG hsep
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, -, ρ, -, -, hpts⟩ := H x hx hxρ
  refine ⟨δ, hδ, fun t v hpt => ?_⟩
  obtain ⟨hρ0, hi, hii, -, hiv, hv, -⟩ := hpts t v hpt
  exact ⟨ρ t v, ⟨norm_pos_iff.1 hpt.1, hρ0, hi, hii, hiv, hv⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`DistOne N Dx` from `GraphPt`, `twoR = twoK + 2` and `PuiseuxAtOne`** -/
theorem distOne_of_graphPt_full (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    (hP : PuiseuxAtOne m₁ m₂ m₃) :
    Nonempty (DistOne N Dx) := by
  classical
  have hHol := AlgBranch.holFDeriv
  obtain ⟨L, rt, b, r₀, Y, A, hbL, hbK, hbsp, hbm, hY, hksp, hkmin, hAL, hArep, hω, hdist⟩ := exists_ptData ED
  set Lf := famAll N (b s₀) ++ L
  set f := listFam Lf
  have hmemL : ∀ x ∈ L, x ∈ specAlg f := fun x hx => mem_specAlg_listFam (List.mem_append_right _ hx)
  have hmemC : ∀ x ∈ chartFam N (b s₀), x ∈ specAlg f := fun x hx =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_left _ hx))
  have hlam : ∀ s a, lamC ED s a ∈ specAlg f := fun s a =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨(s, a), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)))
  have hzi : (zF (Kbar m₁ m₂ m₃) MM.T)⁻¹ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hb : ∀ t j a, b t j a ∈ specAlg f := fun t j a => hmemL _ (hbL t j a)
  -- (B)
  have hB := ptJointSpan_of G ED s₀ f hzi hlam rt b hb hbK hbsp
    (fun t => let ⟨e, h1, h2⟩ := hbm t; ⟨e, h1, hmemL _ h2⟩) Y hY hksp
    (let ⟨e, h1, h2⟩ := hkmin; ⟨e, h1, hmemL _ h2⟩) A (fun j i l => hmemL _ (hAL j i l)) hArep
    (let ⟨e₁, e₂, h1, h2⟩ := hω; ⟨e₁, e₂, h1, hmemL _ h2⟩)
    (fun s s' hss => let ⟨j, h1, h2⟩ := hdist s s' hss; ⟨j, h1, hmemL _ h2⟩) (S45.jointDecomp_proof MM ED)
  -- (A)
  have hA := curveKerMax_of hHol MM S3d.Rsp G hG hR2
  set Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun t v => PtFactsA MM.T G t v ∧ PtFactsB MM.T G t v
  have hΦG : OnGenSub G Φ :=
    onGenSub_and (onGenSub_ptFactsA hHol hU hstrip MM S3d.Rsp G hG hsep)
      (onGenSub_ptFactsB hHol hU hstrip MM S3d.Rsp G hG hsep)
  have hCB := chartCurveBranchG_of (Φ := Φ) hHol (homExists_c1 m₁ m₂ m₃) (pathBranch m₁ m₂ m₃) MM S3d G hG hsep ED sℓ hGP
    s₀ hs₀ (curveKerMaxG_mono hA fun t v (h : Φ t v) => h.1) f hzi hlam (b s₀) (hb s₀)
    (ptJointSpanG_mono hB fun t v (h : Φ t v) => h.2)
  exact distOne_of_bridges N hDx hP (BranchLib.residueBridge_of_puiseux hP)
    (chartAtOne_of_branchG hHol hU hstrip MM S3d.Rsp G hG hsep N f
      hzi (hmemC _ (head_mem_chartFam N (b s₀) (by simp)))
      (fun i a => hmemC _ (nu_mem_chartFam N (b s₀) i a)) (hmemC _ (head_mem_chartFam N (b s₀) (by simp)))
      (b s₀) (hb s₀) (fun j => hbK s₀ j) hΦG hCB)

end S45

end Circle
