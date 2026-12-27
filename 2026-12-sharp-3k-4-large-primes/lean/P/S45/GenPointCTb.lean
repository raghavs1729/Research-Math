import P.S45.GenPointCTa
import P.S45.RootChartZeroExp
import P.S45.GaussFibre
import P.QD.QGTangency

/-!
# S45/GenPointCTb — (Y1) and the Gauss fibre over `ChartTrio`

Bridge to the quarter model: theorems of the graph-point (B6) and root-pin cone restated over a trio `T` with
`ChartTrio T` (`P/S45/ChartTrio.lean`) instead of a matched minimum: same proofs, `MM.T ↦ T`, `nonempty3_of_MM MM ↦
hT.ne3` (or a binder `hn3 : Nonempty3` where the original has no `UnitaryRankBound`), `jointDecomp_proof MM ↦
hT.joint`, `hU MM ↦ hT.rank`, section 3 sub-chart theorems by `_trio` versions (`P/QD/QGChart*.lean`,
`QGTangency.lean`), `GraphPt MM ↦ S3.M17.GraphPtT`; the pass-through `StripTheorem` binder is dropped. Names: `<original>_ct`.
The originals are untouched.
-/

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

section

open MvPolynomial Filter Topology
open S3

set_option maxHeartbeats 4000000 in
/-- `graphY1_of_gauss` over a trio (bridge to the quarter model) -/
theorem graphY1_of_gauss_ct {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
    (S3d : S3Data T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR T = twoK T + 2)
    {ED : EigenData T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.M17.GraphPtT S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hFl : OnlyList i F)
    (hGF : OnGenSub G (GaussFibreAt T G F i)) :
    ∀ g ∈ jointSpace 𝕂 T (ED.lam s₀), nvec N.ν g i ≠ 0 →
      MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o (zF 𝕂 T) (graphVec T N.ν i g)) F = 0 := by
  classical
  intro g hgK hj
  have hHol := AlgBranch.holFDeriv
  obtain ⟨L, rt, b, r₀, Y, A, hbL, hbK, hbsp, hbm, hY, hksp, hkmin, hAL, hArep, hω, hdist⟩ := exists_ptData ED
  obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).1 (hbsp s₀ hgK)
  set γi := (nvec N.ν g i)⁻¹ with hγidef
  set Lf := famAll N (b s₀) ++ (γi :: (List.ofFn cf ++ L))
  set f := listFam Lf
  have hmemL : ∀ x ∈ L, x ∈ specAlg f := fun x hx =>
    mem_specAlg_listFam (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
  have hγf : γi ∈ specAlg f := mem_specAlg_listFam (List.mem_append_right _ List.mem_cons_self)
  have hmemC : ∀ x ∈ chartFam N (b s₀), x ∈ specAlg f := fun x hx =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_left _ hx))
  have hlam : ∀ s a, lamC ED s a ∈ specAlg f := fun s a =>
    mem_specAlg_listFam (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨(s, a), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)))
  have hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hρ : N.ρ ∈ specAlg f := hmemC _ (head_mem_chartFam N (b s₀) (by simp))
  have hν : ∀ i a, N.ν i a ∈ specAlg f := fun i a => hmemC _ (nu_mem_chartFam N (b s₀) i a)
  have hb : ∀ t j a, b t j a ∈ specAlg f := fun t j a => hmemL _ (hbL t j a)
  have hcm : ∀ j, cf j ∈ specAlg f := fun j =>
    mem_specAlg_listFam (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
      ((List.mem_ofFn' cf (cf j)).2 ⟨j, rfl⟩))))
  have hga : ∀ a, g a = ∑ j, cf j * b s₀ j a := fun a => by
    rw [← hcf]; simp [Finset.sum_apply]
  have hgm : ∀ a, g a ∈ specAlg f := fun a => by
    rw [hga a]; exact Subalgebra.sum_mem _ fun j _ => mul_mem (hcm j) (hb s₀ j a)
  -- (B)
  have hB := ptJointSpan_of G ED s₀ f hzi hlam rt b hb hbK hbsp
    (fun t => let ⟨e, h1, h2⟩ := hbm t; ⟨e, h1, hmemL _ h2⟩) Y hY hksp
    (let ⟨e, h1, h2⟩ := hkmin; ⟨e, h1, hmemL _ h2⟩) A (fun j i l => hmemL _ (hAL j i l)) hArep
    (let ⟨e₁, e₂, h1, h2⟩ := hω; ⟨e₁, e₂, h1, hmemL _ h2⟩)
    (fun s s' hss => let ⟨j, h1, h2⟩ := hdist s s' hss; ⟨j, h1, hmemL _ h2⟩) (hT.joint ED)
  -- (A)
  have hA := curveKerMax_of_ct hHol hT.ne3 S3d.Rsp G hG hR2
  set Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun t v =>
    (PtFactsA T G t v ∧ PtFactsB T G t v) ∧ GaussFibreAt T G F i t v
  have hΦG : OnGenSub G Φ :=
    onGenSub_and (onGenSub_and (onGenSub_ptFactsA_ct hHol hT S3d.Rsp G hG hsep)
      (onGenSub_ptFactsB_ct hHol hT S3d.Rsp G hG hsep)) hGF
  have hCB := chartCurveBranchG_of_ct (Φ := Φ) hHol (homExists_c1 m₁ m₂ m₃) (pathBranch m₁ m₂ m₃) hT.ne3 S3d G hG hsep ED sℓ hGP
    s₀ hs₀ (curveKerMaxG_mono hA fun t v (h : Φ t v) => h.1.1) f hzi hlam (b s₀) (hb s₀)
    (ptJointSpanG_mono hB fun t v (h : Φ t v) => h.1.2)
  obtain ⟨hS, hcur⟩ := chartCurves_of_branchG_phi_ct hHol hT S3d.Rsp G hG hsep N f
      hzi hρ hν (hmemC _ (head_mem_chartFam N (b s₀) (by simp)))
      (b s₀) (hb s₀) (fun j => hbK s₀ j) hΦG hCB
  -- the vector and its membership
  set Yv : ZX m₁ m₂ m₃ → 𝕂 := fun o => Option.elim o (zF 𝕂 T) (graphVec T N.ν i g) with hYv
  have hE : ∀ a, xF 𝕂 T a - nvec N.ν (xF 𝕂 T) i * (nvec N.ν g i)⁻¹ * g a ∈ specAlg f :=
    fun a => sub_mem (xF_mem (T := T) a)
      (mul_mem (mul_mem (nvec_mem hν (fun a => xF_mem (T := T) a) i) hγf) (hgm a))
  have hYm : ∀ o, Yv o ∈ specAlg f := by
    intro o
    rcases o with _ | a
    · exact gco_mem f none
    · show graphVec T N.ν i g a ∈ specAlg f
      unfold graphVec
      split_ifs
      · exact hE a
      · exact zero_mem _
  have hr : MvPolynomial.aeval Yv F ∈ specAlg f := aeval_mem_subalg (specAlg f) Yv hYm F
  refine eq_zero_of_curveHom_exp f hr fun c hc => ?_
  obtain ⟨v, kc, ε, H, hε, h1, h2, hΦc, h3, h4, h5, h6⟩ := hcur c hc
  refine ⟨chartCurve T G v kc, v + kc 0, ε, H, hε, fun s hs => rfl, h4, h3, fun s hs => ?_⟩
  obtain ⟨⟨-, ρc, hF⟩, hGs⟩ := hΦc s hs
  set φ := H.hom s
  have hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ =
      Option.elim o (Complex.exp (s : ℂ)) (shiftV T (s : ℂ) (G.y (s : ℂ) v + kc s)) := H.coord s hs
  obtain ⟨k'', hk'', hν'', hval⟩ := y1_point N φ hφ hρ hν hzi (b s₀) (hb s₀) (fun j => hbK s₀ j) hF (h2 s hs).2
    (h5 s hs) i hgm (by
      have e : pvV φ g hgm = ∑ j, pv φ (cf j) (hcm j) • pvV φ (b s₀ j) (hb s₀ j) := by
        funext a
        show pv φ (g a) (hgm a) = _
        rw [pv_congr φ (hga a) (hgm a) (Subalgebra.sum_mem _ fun j _ => mul_mem (hcm j) (hb s₀ j a)),
          pv_sum φ _ _ (fun j => mul_mem (hcm j) (hb s₀ j a)), Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => pv_mul φ _ _ (hcm j) (hb s₀ j a)
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) hj hγf
  obtain ⟨hr', hev⟩ := hom_aeval (specAlg f) φ Yv hYm F
  show φ ⟨_, hr⟩ = 0
  rw [show (⟨_, hr⟩ : specAlg f) = ⟨_, hr'⟩ from rfl, hev]
  have := hGs k'' hk'' hν''
  rw [evalZX] at this
  rw [← this]
  refine eval_congr_onlyList hFl (hφ none) fun a ha => ?_
  show φ ⟨graphVec T N.ν i g a, hYm (some a)⟩ = shiftV T (s : ℂ) (G.y (s : ℂ) v + k'') a
  rw [← hval a]
  show pv φ _ _ = pv φ _ _
  refine pv_congr φ ?_ _ _
  unfold graphVec
  simp only [ha, if_true]

end

section

open MvPolynomial
open S3 Sep

/-- `graphY1_cover_of_gauss` over a trio (bridge to the quarter model) -/
theorem graphY1_cover_of_gauss_ct {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
    (S3d : S3Data T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR T = twoK T + 2)
    {ED : EigenData T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.M17.GraphPtT S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hFl : OnlyList i F)
    (hGF : OnGenSub G (GaussFibreAt T G F i))
    {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ jointSpace 𝕂 T (ED.lam s₀)) (hne : nvec N.ν g i ≠ 0)
    {w : 𝕂} {d : ℕ} (hw : w ^ d = polyBar (X none)) :
    MvPolynomial.aeval (ptY w i (graphVec T N.ν i g)) (coverSubst d F) = 0 :=
  aeval_cover_of hw hFl (fun _ _ => rfl)
    (graphY1_of_gauss_ct hT S3d G hG hsep hR2 hGP hs₀ N i F hFl hGF g hg hne)

end

section

open Matrix Module Circle Fuchs Filter Topology MvPolynomial
open S3

set_option maxHeartbeats 2000000 in
/-- `onGenSub_gaussFibre` over a trio (bridge to the quarter model) -/
theorem onGenSub_gaussFibre_ct {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
    (hb4 : bDs T = bEs T) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G) (hsep : Sep G) (i : Fin 3) {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hF : OnlyList i F) (hvan : ∀ t v, G.Pt t v → Fev T t F (G.y t v) = 0) :
    OnGenSub G (GaussFibreAt T G F i) := by
  classical
  have hHol : HolFDeriv := AlgBranch.holFDeriv
  have hGauss : GaussLinearFibre := AlgBranch.gaussLinearFibre
  have hn := hT.ne3
  obtain ⟨c, hc, hpk⟩ := generic_package_T_trio hHol T hT.rank hT.ne3 hb4
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, hpkx⟩ := hpk Rsp G hG hsep x hx hxρ
  refine ⟨δ, hδ, fun t v hsp => ?_⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  have hsubPt : ∀ t v, (G.sub v₁ δ).Pt t v → G.Pt t v := fun t v h => (hpkx t v h).1
  have ht : t ≠ 0 := norm_pos_iff.1 hsp.1
  obtain ⟨v₀, hpt₀, δG, hδG, hGF⟩ := gauss_seed hHol hGauss hn hG i hv₁ hδ hsubPt hsp.1 hsp.2.1
  set P := projPi hn
  set B : Set (Idx m₁ m₂ m₃ → ℂ) := {u | ‖P u - v₁‖ < δ}
  have hBo : IsOpen B := isOpen_lt (((projPi hn).continuous.sub continuous_const).norm) continuous_const
  have hBc : Convex ℝ B := by
    have : B = (fun u => P u) ⁻¹' Metric.ball v₁ δ := by
      ext u; simp [B, Metric.mem_ball, dist_eq_norm]
    rw [this]
    exact (convex_ball v₁ δ).linear_preimage ((P : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)).restrictScalars ℝ)
  have hBs : ∀ u ∈ B, (G.sub v₁ δ).Pt t (P u) := fun u hu => ⟨hsp.1, hsp.2.1, projPi_mem hn u, hu⟩
  have hBν : ∀ u ∈ B, ∃ k ∈ G.Kker T t (P u), G.nu t (P u) k i ≠ 0 := by
    intro u hu
    obtain ⟨-, Q, -, vs, hvs, hνvs, -⟩ := hpkx t (P u) (hBs u hu)
    exact ⟨vs i, hvs i, by rw [hνvs i]; simp⟩
  have hPv₀ : P v₀ = v₀ := projPi_of_mem hn hpt₀.2.2.1
  have hv₀B : v₀ ∈ B := by show ‖P v₀ - v₁‖ < δ; rw [hPv₀]; exact hpt₀.2.2.2
  have hseed : ∀ᶠ u in 𝓝 v₀, GaussFibreAt T G F i t (P u) := by
    have hcP : Tendsto (fun u => ‖P u - v₀‖) (𝓝 v₀) (𝓝 0) := by
      have hc : Continuous fun u : Idx m₁ m₂ m₃ → ℂ => ‖P u - v₀‖ :=
        ((projPi hn).continuous.sub continuous_const).norm
      simpa [hPv₀] using hc.tendsto v₀
    filter_upwards [hcP.eventually (gt_mem_nhds hδG), hBo.mem_nhds hv₀B] with u hu huB
    obtain ⟨hPt, Q, H2, vs, hvs, hνvs, h1⟩ := hpkx t (P u) (hBs u huB)
    exact gaussFibre_of_linear hHol hn hG hsep i hF hvan hPt Q H2 hvs hνvs h1 hδG (hGF (P u) hu)
  have key := gaussFibre_spread hHol hn hG i F ht hBo hBc (fun u hu => hsubPt _ _ (hBs u hu)) hBν hv₀B hseed
  have hvB : v ∈ B := by show ‖P v - v₁‖ < δ; rw [projPi_of_mem hn hsp.2.2.1]; exact hsp.2.2.2
  have := key v hvB
  rwa [projPi_of_mem hn hsp.2.2.1] at this

/-- `onGenSub_gaussFibre_S3` over a trio (bridge to the quarter model) -/
theorem onGenSub_gaussFibre_S3_ct {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
    (hb4 : bDs T = bEs T) (S3d : S3Data T) (hsep : S3.G16.ChartSep S3d.G) (i : Fin 3) :
    OnGenSub S3d.G (GaussFibreAt T S3d.G (S3d.f i) i) :=
  onGenSub_gaussFibre_ct hT hb4 S3d.Rsp S3d.G S3d.hG hsep i (S3d.hf i).1.1
    (fev_graph_of_projEq (S3d.hf i).1)

open Sep in
/-- `graphY1_cover_S3` over a trio (bridge to the quarter model) -/
theorem graphY1_cover_S3_ct {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
    (hb4 : bDs T = bEs T) (S3d : S3Data T)
    (hsep : S3.G16.ChartSep S3d.G) (hR2 : twoR T = twoK T + 2)
    {ED : EigenData T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.M17.GraphPtT S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3)
    {g : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃} (hg : g ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀))
    (hne : nvec N.ν g i ≠ 0)
    {w : Kbar m₁ m₂ m₃} {d : ℕ} (hw : w ^ d = polyBar (X none)) :
    MvPolynomial.aeval (ptY w i (graphVec T N.ν i g)) (coverSubst d (S3d.f i)) = 0 :=
  graphY1_cover_of_gauss_ct hT S3d S3d.G S3d.hG hsep hR2 hGP hs₀ N i (S3d.f i) (S3d.hf i).1.1
    (onGenSub_gaussFibre_S3_ct hT hb4 S3d hsep i) hg hne hw

end

end S45

end Circle
