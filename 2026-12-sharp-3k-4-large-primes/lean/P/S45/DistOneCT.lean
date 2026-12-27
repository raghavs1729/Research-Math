import P.S45.GenPointCTa

/-!
# S45/DistOneCT — `DistOne N Dx` over a chart trio (the value at `z = 1`, for the quarter's `qgap_mix`)

`distOne_of_graphPt_full` (`ChartOneAll`, matched minimum) restated over `ChartTrio`, with the trio forms of the
chart pieces (`P/S45/GenPointCTa.lean`): `curveKerMax_of_ct`, `onGenSub_ptFactsA_ct`, `onGenSub_ptFactsB_ct`,
`chartCurveBranchG_of_ct`, `chartCurves_of_branchG_ct`; `ptJointSpan_of` and `exists_ptData` are already trio
statements; `ChartTrio.joint` replaces `jointDecomp_proof`. Source: w2-a7.tex `prop:w2-mixed`, "Vanishing at one".

* `chartAtOne_of_branchG_ct`: `chartAtOne_of_branchG` over a chart trio.
* **`distOne_ct`**: `DistOne N Dx` from `GraphPtT`, `twoR = twoK + 2`, a separated chart and `PuiseuxAtOne`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- `chartAtOne_of_branchG` over a chart trio -/
theorem chartAtOne_of_branchG_ct {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (hHol : S3.HolFDeriv)
    {T : Trio m₁ m₂ m₃} (hT : ChartTrio T) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ} (f : Fin k → 𝕂)
    (hzi : (zF 𝕂 T)⁻¹ ∈ specAlg f) (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)
    (hUi : (uProd m₁ m₂ m₃)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 T (ED.lam s₀))
    (hΦG : OnGenSub G Φ) (hB : ChartCurveBranchG Φ T G f b hb) : ChartAtOne N := by
  obtain ⟨hS, h⟩ := chartCurves_of_branchG_ct hHol hT Rsp G hG hsep N f hzi hρ hν hUi b hb hbK hΦG hB
  refine ⟨k, f, hS, fun c hc => ?_⟩
  obtain ⟨v, kc, ε, H, hε, -, -, hx, hlim, -, hl⟩ := h c hc
  exact ⟨⟨ε, hε, _, H.hom, H.coord, H.cont, _, hlim⟩, hx, hl⟩

set_option maxHeartbeats 4000000 in
/-- **`DistOne N Dx` over a chart trio** from `GraphPtT`, `twoR = twoK + 2` and `PuiseuxAtOne` -/
theorem distOne_ct {T : Trio m₁ m₂ m₃} (hT : ChartTrio T) (S3d : S3Data T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR T = twoK T + 2)
    {ED : EigenData T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.M17.GraphPtT S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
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
  have hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hb : ∀ t j a, b t j a ∈ specAlg f := fun t j a => hmemL _ (hbL t j a)
  -- (B)
  have hB := ptJointSpan_of G ED s₀ f hzi hlam rt b hb hbK hbsp
    (fun t => let ⟨e, h1, h2⟩ := hbm t; ⟨e, h1, hmemL _ h2⟩) Y hY hksp
    (let ⟨e, h1, h2⟩ := hkmin; ⟨e, h1, hmemL _ h2⟩) A (fun j i l => hmemL _ (hAL j i l)) hArep
    (let ⟨e₁, e₂, h1, h2⟩ := hω; ⟨e₁, e₂, h1, hmemL _ h2⟩)
    (fun s s' hss => let ⟨j, h1, h2⟩ := hdist s s' hss; ⟨j, h1, hmemL _ h2⟩) (hT.joint ED)
  -- (A)
  have hA := curveKerMax_of_ct hHol hT.ne3 S3d.Rsp G hG hR2
  set Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun t v => PtFactsA T G t v ∧ PtFactsB T G t v
  have hΦG : OnGenSub G Φ :=
    onGenSub_and (onGenSub_ptFactsA_ct hHol hT S3d.Rsp G hG hsep)
      (onGenSub_ptFactsB_ct hHol hT S3d.Rsp G hG hsep)
  have hCB := chartCurveBranchG_of_ct (Φ := Φ) hHol (homExists_c1 m₁ m₂ m₃) (pathBranch m₁ m₂ m₃) hT.ne3 S3d G hG
    hsep ED sℓ hGP s₀ hs₀ (curveKerMaxG_mono hA fun t v (h : Φ t v) => h.1) f hzi hlam (b s₀) (hb s₀)
    (ptJointSpanG_mono hB fun t v (h : Φ t v) => h.2)
  exact distOne_of_bridges N hDx hP (BranchLib.residueBridge_of_puiseux hP)
    (chartAtOne_of_branchG_ct hHol hT S3d.Rsp G hG hsep N f
      hzi (hmemC _ (head_mem_chartFam N (b s₀) (by simp)))
      (fun i a => hmemC _ (nu_mem_chartFam N (b s₀) i a)) (hmemC _ (head_mem_chartFam N (b s₀) (by simp)))
      (b s₀) (hb s₀) (fun j => hbK s₀ j) hΦG hCB)

end S45

end Circle
