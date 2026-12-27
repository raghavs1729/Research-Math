import P.S3.ChartHessGen
import P.QD.Chart19

/-!
# QD/QGChart — the section 3 sub-chart theorems for any trio with the unitary bound, and at the quarter

The quarter-specific part of the chart inputs (`QuarterChartInput`, the distinguished form handover (a): the bridge application uses
`S3.kernelSplit_generic`, `S3.normalMaps_generic`, `S3.secondForms_identity_generic`, `S3.hessianIdentities_generic`
). Those are stated for a `MatchedMinimum` with `UnitaryRankBound` and
`StripTheorem`; their proofs use the matched minimum only through `MM.T`, the nonemptiness of the three lists
(`nonempty3_of_MM`) and the unitary bound `2r ≤ 2k + 2` for `MM.T` (`hU MM`, once, in `secondForms_identity_good`);
`StripTheorem` is not used. The source uses the same lemmas at `a = 1/4` (`w3-setup.tex` (I8): "Lemma
`lem:w2-central` is available"; `w3-norm.tex` l.21–55, `lem:w3-Zprops`).

* `S3.*_trio` — the same statements and proofs (copied verbatim by a script; the only changes: the binder
  `(MM : MatchedMinimum m₁ m₂ m₃)` becomes `(T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
  (hn3 : Nonempty3 m₁ m₂ m₃)`, `MM.T ↦ T`, `hU MM ↦ hUT`, `nonempty3_of_MM MM ↦ hn3`, the unused `hU`, `hstrip`
  binders dropped). The six section 3 files they need (`ChartFirst`, `ChartHess`, `ChartHessGen`, `ChartNilp`,
  `ChartSecondId`, `ChartThird`) are copied unchanged.
* `QD.quarter_*_generic` — the instances at a quarter model: unitary bound `QA.quarterUnitaryRankBound` (proved),
  `b_D = b_E` by Q16 `QA.quarter_bD_eq_bE_proved` (proved), lists nonempty (`quarter_nonempty3`).
  Remaining hypothesis: the library fact `S3.HolFDeriv` (as in the main case).
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ}

-- from P/S3/ChartKernel.lean, `kernelStructure_dim`, matched minimum replaced by a trio with the unitary bound
/-- **B3.2 (i)**, first conjunct and "tangent ⇒ kills `K × K`": at every chart point -/
theorem kernelStructure_dim_trio (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ)
    (hpt : G.Pt t v) :
    Module.finrank ℂ (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin) =
        Fintype.card (Idx m₁ m₂ m₃) - twoK T ∧
      ∀ d, (∃ w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
          d = fderiv ℂ (fun v' => G.y t v') v w) →
        ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v, tau3 T t d h l = 0 := by
  have hn := hn3
  refine ⟨finrank_Kker hG hpt, ?_⟩
  rintro d ⟨w, hw, rfl⟩ h hh l hl
  rw [fderiv_y_apply (differentiableAt_p hG (pt_mem_box G hpt)), tau3_eq_tri]
  exact chart_tangent_kills hn hG hpt hw ((mem_Kker_iff _ _ _ _ _).1 hh) ((mem_Kker_iff _ _ _ _ _).1 hl)

-- from P/S3/ChartKernel.lean, `kernelStructure_nondeg`, matched minimum replaced by a trio with the unitary bound
/-- **B3.2 (i)** at a nondegenerate chart point: conclusion, verbatim -/
theorem kernelStructure_nondeg_trio (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G)
    (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (hpt : G.Pt t v) (hnd : NondegPt T G t v) :
    Module.finrank ℂ (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin) =
        Fintype.card (Idx m₁ m₂ m₃) - twoK T ∧
      ∀ d, (∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v, tau3 T t d h l = 0) ↔
        ∃ w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
          d = fderiv ℂ (fun v' => G.y t v') v w := by
  have hn := hn3
  obtain ⟨h1, h2⟩ := kernelStructure_dim_trio T hUT hn3 Rsp G hG t v hpt
  refine ⟨h1, fun d => ⟨fun hC => ?_, h2 d⟩⟩
  obtain ⟨u, hu, D, hD⟩ := normalData_of_nondegPt hn hG hpt hnd
  have hN : nrm (tri (T.tauExp t)) u d = 0 := by
    refine (D.cz_iff d).1 fun h hh l hl => ?_
    rw [← tau3_eq_tri]
    exact hC h ((mem_Kker_iff _ _ _ _ _).2 hh) l ((mem_Kker_iff _ _ _ _ _).2 hl)
  obtain ⟨w, hw, rfl⟩ := (hD d).1 hN
  exact ⟨w, hw, (fderiv_y_apply (differentiableAt_p hG (pt_mem_box G hpt)) w).symm⟩

set_option maxHeartbeats 1000000 in

-- from P/S3/ChartKernel.lean, `kernelSplit_nondeg`, matched minimum replaced by a trio with the unitary bound
/-- **B3.2 (ii)–(v)** at a nondegenerate chart point: conclusion, verbatim -/
theorem kernelSplit_nondeg_trio (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G)
    (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (hpt : G.Pt t v) (hnd : NondegPt T G t v) :
    let K := LinearMap.ker (T.Lt t (G.y t v)).mulVecLin
    let Cz : (Idx m₁ m₂ m₃ → ℂ) → Prop := fun d => ∀ h ∈ K, ∀ l ∈ K, tau3 T t d h l = 0
    ∃ (U : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (ν : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
      U ≤ K ∧ Module.finrank ℂ U = 3 ∧
      (∃ u₀ ∈ U, ∃ u₁ ∈ U, ∃ u₂ ∈ U, tau3 T t u₀ u₁ u₂ ≠ 0) ∧ (∀ d ∈ U, Cz d → d = 0) ∧
      (∀ d, ν d ∈ U) ∧ (∀ d ∈ U, ν d = d) ∧
        (∀ d, ∀ h ∈ K, ∀ l ∈ K, tau3 T t d h l = tau3 T t (ν d) h l) ∧
      (∀ d ∈ U, d ∈ K → Cz d → d = 0) ∧ (∀ k ∈ K, ∃ h₀ ∈ K, Cz h₀ ∧ ∃ u ∈ U, k = h₀ + u) ∧
      (∀ h₀ ∈ K, Cz h₀ → ∀ k ∈ K, ∀ d, tau3 T t h₀ k d = 0) ∧
      (∀ d, ∀ k₁ ∈ K, ∀ k₂ ∈ K, tau3 T t d k₁ k₂ = tau3 T t (ν d) (ν k₁) (ν k₂)) := by
  intro K Cz
  have hn := hn3
  obtain ⟨u, -, D, -⟩ := normalData_of_nondegPt hn hG hpt hnd
  have hK : ∀ k, k ∈ K ↔ tri (T.tauExp t) (G.y t v) k = 0 := fun k => mem_ker_iff _ _ _ _
  have hCz : ∀ d, Cz d ↔ nrm (tri (T.tauExp t)) u d = 0 := by
    intro d
    rw [← D.cz_iff d]
    constructor
    · intro H h hh l hl
      have := H h ((hK h).2 hh) l ((hK l).2 hl)
      rwa [tau3_eq_tri] at this
    · intro H h hh l hl
      rw [tau3_eq_tri]; exact H h ((hK h).1 hh) l ((hK l).1 hl)
  have hUmem : ∀ d, d ∈ Submodule.span ℂ (Set.range u) ↔ ∃ a, d = uComb u a := D.mem_span_iff
  have hUK : Submodule.span ℂ (Set.range u) ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact (hK _).2 (D.ker l)
  have hUz : ∀ d ∈ Submodule.span ℂ (Set.range u), Cz d → d = 0 := by
    intro d hd hc
    obtain ⟨a, rfl⟩ := (hUmem d).1 hd
    rw [hCz, D.alt.nrm_uComb] at hc
    rw [(smul_eq_zero.1 hc).resolve_left D.vol]
    simp [uComb]
  have hνU : ∀ d, D.nuL d ∈ Submodule.span ℂ (Set.range u) := fun d => by
    rw [D.nuL_apply]; exact (hUmem _).2 ⟨_, rfl⟩
  have hνK : ∀ d, D.nuL d ∈ K := fun d => hUK (hνU d)
  have hνid : ∀ d ∈ Submodule.span ℂ (Set.range u), D.nuL d = d := by
    intro d hd
    obtain ⟨a, rfl⟩ := (hUmem d).1 hd
    rw [D.nuL_apply, NormalData.nu, D.alt.nrm_uComb, smul_smul, inv_mul_cancel₀ D.vol, one_smul]
  have hsub : ∀ d, Cz (d - D.nuL d) := fun d => by rw [hCz, D.nuL_apply]; exact D.nrm_sub_nu d
  have hτsub : ∀ d, ∀ h ∈ K, ∀ l ∈ K, tau3 T t d h l = tau3 T t (D.nuL d) h l := by
    intro d h hh l hl
    have := hsub d h hh l hl
    rw [tau3_eq_tri, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero] at this
    rw [tau3_eq_tri, tau3_eq_tri]; exact this
  have hkill : ∀ h₀ ∈ K, Cz h₀ → ∀ k ∈ K, ∀ d, tau3 T t h₀ k d = 0 := by
    intro h₀ hh₀ hc k hk d
    rw [tau3_eq_tri]
    exact D.kill ((hK h₀).1 hh₀) ((hCz h₀).1 hc) ((hK k).1 hk) d
  have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range u)) = 3 := by
    rw [finrank_span_eq_card D.linearIndependent, Fintype.card_fin]
  have hvol : ∃ u₀ ∈ Submodule.span ℂ (Set.range u), ∃ u₁ ∈ Submodule.span ℂ (Set.range u),
      ∃ u₂ ∈ Submodule.span ℂ (Set.range u), tau3 T t u₀ u₁ u₂ ≠ 0 :=
    ⟨u 0, Submodule.subset_span ⟨0, rfl⟩, u 1, Submodule.subset_span ⟨1, rfl⟩,
      u 2, Submodule.subset_span ⟨2, rfl⟩, by rw [tau3_eq_tri]; exact D.vol⟩
  have hdec : ∀ k ∈ K, ∃ h₀ ∈ K, Cz h₀ ∧ ∃ u' ∈ Submodule.span ℂ (Set.range u), k = h₀ + u' :=
    fun k hk => ⟨k - D.nuL k, K.sub_mem hk (hνK k), hsub k, D.nuL k, hνU k, (sub_add_cancel k _).symm⟩
  have hdet : ∀ d, ∀ k₁ ∈ K, ∀ k₂ ∈ K,
      tau3 T t d k₁ k₂ = tau3 T t (D.nuL d) (D.nuL k₁) (D.nuL k₂) := by
    intro d k₁ hk₁ k₂ hk₂
    have hA := alt3_tauExp T t
    rw [hτsub d k₁ hk₁ k₂ hk₂]
    have e1 : tau3 T t (D.nuL d) k₁ k₂ = tau3 T t (D.nuL d) (D.nuL k₁) k₂ := by
      have h0 := hkill _ (K.sub_mem hk₁ (hνK k₁)) (hsub k₁) k₂ hk₂ (D.nuL d)
      rw [tau3_eq_tri, hA.cyc (D.nuL d) (k₁ - D.nuL k₁) k₂, map_sub, LinearMap.sub_apply] at h0
      rw [tau3_eq_tri, tau3_eq_tri]; exact sub_eq_zero.1 h0
    have e2 : tau3 T t (D.nuL d) (D.nuL k₁) k₂ = tau3 T t (D.nuL d) (D.nuL k₁) (D.nuL k₂) := by
      have h0 := hkill _ (K.sub_mem hk₂ (hνK k₂)) (hsub k₂) (D.nuL d) (hνK d) (D.nuL k₁)
      rw [tau3_eq_tri, hA.cyc' (D.nuL d) (D.nuL k₁) (k₂ - D.nuL k₂), map_sub] at h0
      rw [tau3_eq_tri, tau3_eq_tri]; exact sub_eq_zero.1 h0
    rw [e1, e2]
  exact ⟨Submodule.span ℂ (Set.range u), D.nuL, hUK, hdim, hvol, hUz, hνU, hνid, hτsub,
    fun d hd _ hc => hUz d hd hc, hdec, hkill, hdet⟩

/-! ### nondegenerate points near a generic base point -/

-- from P/S3/ChartKernel.lean, `kernelStructure_generic`, matched minimum replaced by a trio with the unitary bound
/-- **B3.2 (i), corrected**: verbatim on a sub-chart at a generic base point -/
theorem kernelStructure_generic_trio (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v → G.Pt t v ∧
        Module.finrank ℂ (LinearMap.ker (T.Lt t ((G.sub (projE' x) δ).y t v)).mulVecLin) =
            Fintype.card (Idx m₁ m₂ m₃) - twoK T ∧
          ∀ d, (∀ h ∈ (G.sub (projE' x) δ).Kker T t v, ∀ l ∈ (G.sub (projE' x) δ).Kker T t v,
              tau3 T t d h l = 0) ↔
            ∃ w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
              d = fderiv ℂ (fun v' => (G.sub (projE' x) δ).y t v') v w := by
  have hn := hn3
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block T hn
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_sub_nondeg hn hG hJ hcard hxρ (hcA x hx)
  exact ⟨δ, hδ, fun t v hpt => ⟨(h t v hpt).1,
    kernelStructure_nondeg_trio T hUT hn3 Rsp G hG t v (h t v hpt).1 (h t v hpt).2⟩⟩

-- from P/S3/ChartKernel.lean, `kernelSplit_generic`, matched minimum replaced by a trio with the unitary bound
/-- **B3.2 (ii)–(v), corrected**: verbatim on a sub-chart at a generic base point -/
theorem kernelSplit_generic_trio (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v → G.Pt t v ∧
        let K := LinearMap.ker (T.Lt t ((G.sub (projE' x) δ).y t v)).mulVecLin
        let Cz : (Idx m₁ m₂ m₃ → ℂ) → Prop := fun d => ∀ h ∈ K, ∀ l ∈ K, tau3 T t d h l = 0
        ∃ (U : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (ν : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
          U ≤ K ∧ Module.finrank ℂ U = 3 ∧
          (∃ u₀ ∈ U, ∃ u₁ ∈ U, ∃ u₂ ∈ U, tau3 T t u₀ u₁ u₂ ≠ 0) ∧ (∀ d ∈ U, Cz d → d = 0) ∧
          (∀ d, ν d ∈ U) ∧ (∀ d ∈ U, ν d = d) ∧
            (∀ d, ∀ h ∈ K, ∀ l ∈ K, tau3 T t d h l = tau3 T t (ν d) h l) ∧
          (∀ d ∈ U, d ∈ K → Cz d → d = 0) ∧ (∀ k ∈ K, ∃ h₀ ∈ K, Cz h₀ ∧ ∃ u ∈ U, k = h₀ + u) ∧
          (∀ h₀ ∈ K, Cz h₀ → ∀ k ∈ K, ∀ d, tau3 T t h₀ k d = 0) ∧
          (∀ d, ∀ k₁ ∈ K, ∀ k₂ ∈ K, tau3 T t d k₁ k₂ = tau3 T t (ν d) (ν k₁) (ν k₂)) := by
  have hn := hn3
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block T hn
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_sub_nondeg hn hG hJ hcard hxρ (hcA x hx)
  exact ⟨δ, hδ, fun t v hpt => ⟨(h t v hpt).1,
    kernelSplit_nondeg_trio T hUT hn3 Rsp G hG t v (h t v hpt).1 (h t v hpt).2⟩⟩

-- from P/S3/ChartNormalGen.lean, `normalMaps_sub`, matched minimum replaced by a trio with the unitary bound
/-- **B3.5, corrected**: conclusion verbatim on a sub-chart at a generic base point -/
theorem normalMaps_sub_trio (hHol : HolFDeriv)
    (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hn : Nonempty3 m₁ m₂ m₃) {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    (v₁ : Idx m₁ m₂ m₃ → ℂ) (hxρ : ‖v₁ - G.v₀‖ < G.ρ) (hA₁ : (blkA J (Nm T hn 0 v₁ 0)).det ≠ 0) :
    ∃ δ > 0, (∀ t v, (G.sub (v₁) δ).Pt t v → G.Pt t v) ∧
    ∃ ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ,
      DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ρ tv.1 tv.2)
        (Metric.ball 0 (G.sub (v₁) δ).ε ×ˢ Metric.ball (G.sub (v₁) δ).v₀ (G.sub (v₁) δ).ρ) ∧
      (∀ v, ‖v - (G.sub (v₁) δ).v₀‖ < (G.sub (v₁) δ).ρ → ρ 0 v = 1) ∧
      ∀ t v, (G.sub (v₁) δ).Pt t v →
        ρ t v ≠ 0 ∧
        (∀ c : Fin 3 → ℂ, ∃ h ∈ (G.sub (v₁) δ).Kker T t v, (G.sub (v₁) δ).nu t v h = c) ∧
        (∀ p, ∀ h ∈ (G.sub (v₁) δ).Kker T t v, ∀ l ∈ (G.sub (v₁) δ).Kker T t v,
          tau3 T t p h l = ρ t v * FocalChart.det3 ((G.sub (v₁) δ).nu t v p)
            ((G.sub (v₁) δ).nu t v h) ((G.sub (v₁) δ).nu t v l)) ∧
        (∀ h ∈ (G.sub (v₁) δ).Kker T t v, ∀ l ∈ (G.sub (v₁) δ).Kker T t v, ∀ p,
          (G.sub (v₁) δ).theta T t v (ρ t v) h l p = 0) ∧
        (G.sub (v₁) δ).y t v ∈ (G.sub (v₁) δ).H0 T t v ∧
        (∀ z, (∀ p, (G.sub (v₁) δ).ωth T t v (ρ t v) z p = 0) ↔
          z ∈ (G.sub (v₁) δ).Kker T t v) ∧
        (∀ h ∈ (G.sub (v₁) δ).Kker T t v, ∃ A, (G.sub (v₁) δ).Represents T t v (ρ t v) h A) ∧
        (∀ h ∈ (G.sub (v₁) δ).Kker T t v, ∀ A, (G.sub (v₁) δ).Represents T t v (ρ t v) h A →
          ∀ z p, (G.sub (v₁) δ).ωth T t v (ρ t v) (A z) p =
            (G.sub (v₁) δ).ωth T t v (ρ t v) z (A p)) := by
  classical
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), v₁) with hz₀def
  have hz₀ : z₀ ∈ box G := (mem_box_iff G z₀).2 ⟨by show ‖(0 : ℂ)‖ < G.ε; simpa using hG.2.1, hxρ⟩
  have hΔ0 : blkF T hn J G z₀ ≠ 0 := by
    show ((Mt T hn z₀ (pu G z₀)).submatrix (jv J) (jv J)).det ≠ 0
    rw [Mt_zero_sub T hn hJ]; exact hA₁
  have cΔ : ContinuousAt (blkF T hn J G) z₀ :=
    continuousAt_Mt_det (T := T) hn J (differentiableAt_pu hG hz₀).continuousAt
  have cden : ContinuousAt (denF T hn J G) z₀ := (differentiableAt_denF hHol hn J hG hz₀).continuousAt
  have hden₀ : denF T hn J G z₀ ≠ 0 := by
    rw [hz₀def, denF_zero hn hJ]; exact pow_ne_zero _ hΔ0
  have hboxev : ∀ᶠ z in 𝓝 z₀, z ∈ box G := (isOpen_box G).mem_nhds hz₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((local_nondeg hn hG hJ hcard hxρ hA₁).and (hboxev.and
      ((cΔ.eventually_ne hΔ0).and (cden.eventually_ne hden₀))))
  have hsub_ball : ∀ t v, ‖t‖ < δ → ‖v - v₁‖ < δ → dist (t, v) z₀ < δ := fun t v ht hv => by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]; exact ⟨ht, hv⟩
  have hPt : ∀ t v, (G.sub v₁ δ).Pt t v → G.Pt t v := fun t v hpt =>
    ((hball (FocalChart.sub_dist hpt)).1 (norm_pos_iff.1 hpt.1) hpt.2.2.1).1
  refine ⟨δ, hδ, hPt, fun t v => numF T hn J G (t, v) / denF T hn J G (t, v), ?_, ?_, ?_⟩
  · -- holomorphy
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have hz := hball (hsub_ball t v ht hv)
    have h := (differentiableAt_numF hn J hG hz.2.1).mul ((differentiableAt_denF hHol hn J hG hz.2.1).inv hz.2.2.2)
    show DifferentiableWithinAt ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      numF T hn J G (tv.1, tv.2) / denF T hn J G (tv.1, tv.2)) _ (t, v)
    simp only [Prod.mk.eta, div_eq_mul_inv]
    exact h.differentiableWithinAt
  · intro v hv
    have hz := hball (hsub_ball 0 v (by simpa using hδ) hv)
    show numF T hn J G (0, v) / denF T hn J G (0, v) = 1
    rw [numF_zero hn hJ, denF_zero hn hJ]
    exact div_self (pow_ne_zero _ hz.2.2.1)
  · intro t v hpt
    have hpt' := hPt t v hpt
    have hz := hball (FocalChart.sub_dist hpt)
    obtain ⟨-, -, hUK, hvol, -⟩ := hz.1 (norm_pos_iff.1 hpt.1) hpt.2.2.1
    have hnd : NondegPt T G t v :=
      ⟨uz T hn J (pu G) (t, v), fun l => (mem_Kker_iff _ _ _ _ _).2 (hUK l), by rw [tau3_eq_tri]; exact hvol⟩
    obtain ⟨ρ₀, hρ0, hi, hrel, hiii, hiv, hv', hvi, hsa⟩ := normalMaps_pt hn hG hsep hpt' hnd
    have hρ : ρ₀ = numF T hn J G (t, v) / denF T hn J G (t, v) := by
      have := hrel (uz T hn J (pu G) (t, v) 0) (uz T hn J (pu G) (t, v) 1)
        ((mem_Kker_iff _ _ _ _ _).2 (hUK 1)) (uz T hn J (pu G) (t, v) 2) ((mem_Kker_iff _ _ _ _ _).2 (hUK 2))
      rw [tau3_eq_tri, det3_eq] at this
      rw [eq_div_iff hz.2.2.2]
      exact this.symm
    beta_reduce
    rw [← hρ]
    exact ⟨hρ0, hi, hrel, hiii, hiv, hv', hvi, hsa⟩

set_option maxHeartbeats 1000000 in

-- from P/S3/ChartNormalGen.lean, `normalMaps_generic`, matched minimum replaced by a trio with the unitary bound
/-- **B3.5, corrected**: conclusion verbatim on a sub-chart at a generic base point -/
theorem normalMaps_generic_trio (hHol : HolFDeriv)
    (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, (∀ t v, (G.sub (projE' x) δ).Pt t v → G.Pt t v) ∧
    ∃ ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ,
      DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ρ tv.1 tv.2)
        (Metric.ball 0 (G.sub (projE' x) δ).ε ×ˢ Metric.ball (G.sub (projE' x) δ).v₀ (G.sub (projE' x) δ).ρ) ∧
      (∀ v, ‖v - (G.sub (projE' x) δ).v₀‖ < (G.sub (projE' x) δ).ρ → ρ 0 v = 1) ∧
      ∀ t v, (G.sub (projE' x) δ).Pt t v →
        ρ t v ≠ 0 ∧
        (∀ c : Fin 3 → ℂ, ∃ h ∈ (G.sub (projE' x) δ).Kker T t v, (G.sub (projE' x) δ).nu t v h = c) ∧
        (∀ p, ∀ h ∈ (G.sub (projE' x) δ).Kker T t v, ∀ l ∈ (G.sub (projE' x) δ).Kker T t v,
          tau3 T t p h l = ρ t v * FocalChart.det3 ((G.sub (projE' x) δ).nu t v p)
            ((G.sub (projE' x) δ).nu t v h) ((G.sub (projE' x) δ).nu t v l)) ∧
        (∀ h ∈ (G.sub (projE' x) δ).Kker T t v, ∀ l ∈ (G.sub (projE' x) δ).Kker T t v, ∀ p,
          (G.sub (projE' x) δ).theta T t v (ρ t v) h l p = 0) ∧
        (G.sub (projE' x) δ).y t v ∈ (G.sub (projE' x) δ).H0 T t v ∧
        (∀ z, (∀ p, (G.sub (projE' x) δ).ωth T t v (ρ t v) z p = 0) ↔
          z ∈ (G.sub (projE' x) δ).Kker T t v) ∧
        (∀ h ∈ (G.sub (projE' x) δ).Kker T t v, ∃ A, (G.sub (projE' x) δ).Represents T t v (ρ t v) h A) ∧
        (∀ h ∈ (G.sub (projE' x) δ).Kker T t v, ∀ A, (G.sub (projE' x) δ).Represents T t v (ρ t v) h A →
          ∀ z p, (G.sub (projE' x) δ).ωth T t v (ρ t v) (A z) p =
            (G.sub (projE' x) δ).ωth T t v (ρ t v) z (A p)) := by
  have hn := hn3
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block T hn
  exact ⟨c, hc, fun x hx hxρ =>
    normalMaps_sub_trio hHol T hUT hn3 Rsp G hG hsep hn hJ hcard (projE' x) hxρ (hcA x hx)⟩

-- from P/S3/ChartSecond3.lean, `secondForms_identity_good`, matched minimum replaced by a trio with the unitary bound
/-- **B3.6, corrected (pointwise)**: the original statement with two added hypotheses at the point,
`NondegPt` and `BEGood` -/
theorem secondForms_identity_good_trio
    (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hb4 : bDs T = bEs T)
    (ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (hpt : G.Pt t v)
    (hρ : ∀ p, ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v,
      tau3 T t p h l = ρ t v * FocalChart.det3 (G.nu t v p) (G.nu t v h) (G.nu t v l))
    (hnd : NondegPt T G t v) (hbE : BEGood G T t v (ρ t v)) :
    ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ G.Kker T t v) ∧
      (∀ j, G.nu t v (vs j) = Pi.single j 1) ∧
      ∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
        (∀ j, G.Represents T t v (ρ t v) (vs j) (A j)) →
        ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ onList i → q ∈ onList i → ∀ j k,
          G.ωth T t v (ρ t v) (A j p) (A k q) = -G.ωth T t v (ρ t v) (A k p) (A j q) := by
  have hn := hn3
  obtain ⟨Q⟩ := exists_goodPt hn hG hsep hpt hnd
  exact Q.secondForms_pt (hUT) (pt_rank hG hpt) hb4 hρ hbE

-- from P/S3/ChartSecondGen.lean, `secondForms_identity_generic`, matched minimum replaced by a trio with the unitary bound
/-- **B3.6, corrected**: the original statement verbatim at every chart point of a sub-chart at a generic base point -/
theorem secondForms_identity_generic_trio
    (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hb4 : bDs T = bEs T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, (∀ t v, (G.sub (projE' x) δ).Pt t v → G.Pt t v) ∧
      ∀ (ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ), (G.sub (projE' x) δ).Pt t v →
      (∀ p, ∀ h ∈ (G.sub (projE' x) δ).Kker T t v, ∀ l ∈ (G.sub (projE' x) δ).Kker T t v,
        tau3 T t p h l = ρ t v * FocalChart.det3 ((G.sub (projE' x) δ).nu t v p)
          ((G.sub (projE' x) δ).nu t v h) ((G.sub (projE' x) δ).nu t v l)) →
      ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ (G.sub (projE' x) δ).Kker T t v) ∧
        (∀ j, (G.sub (projE' x) δ).nu t v (vs j) = Pi.single j 1) ∧
        ∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
          (∀ j, (G.sub (projE' x) δ).Represents T t v (ρ t v) (vs j) (A j)) →
          ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ onList i → q ∈ onList i → ∀ j k,
            (G.sub (projE' x) δ).ωth T t v (ρ t v) (A j p) (A k q) =
              -(G.sub (projE' x) δ).ωth T t v (ρ t v) (A k p) (A j q) := by
  have hn := hn3
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := generic_block T hn
  obtain ⟨f, hf, hfA⟩ := exists_bE_minor hn T hJ hcard hc₁ hc₁A
  refine ⟨c₁ * f, mul_ne_zero hc₁ hf, fun x hx hxρ => ?_⟩
  rw [MvPolynomial.eval_mul] at hx
  have hA₁ := hc₁A x (left_ne_zero_of_mul hx)
  obtain ⟨N, l, P, Q, coef, r, c, hP, hQ, hmin⟩ := hfA x (right_ne_zero_of_mul hx)
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), projE' x)
  have hz₀ : z₀ ∈ box G := (mem_box_iff G z₀).2 ⟨by show ‖(0 : ℂ)‖ < G.ε; simpa using hG.2.1, hxρ⟩
  have hboxev : ∀ᶠ z in 𝓝 z₀, z ∈ box G := (isOpen_box G).mem_nhds hz₀
  have hpev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (pu G) z := hboxev.mono fun z hz => differentiableAt_pu hG hz
  have hrev : ∀ᶠ z in 𝓝 z₀, z.1 ≠ 0 → z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (T.Lt z.1 (z.2 + z.1 • eOf (pu G z))).rank = twoK T :=
    hboxev.mono fun z hz ht hv => pt_rank hG (pt_of_box G hz ht hv)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((local_nondeg hn hG hJ hcard hxρ hA₁).and
    (local_gram T hn hJ hcard hA₁ l P Q coef r c hP hQ hmin hpev hrev))
  refine ⟨δ, hδ, fun t v hpt => ((hball (FocalChart.sub_dist hpt)).1 (norm_pos_iff.1 hpt.1) hpt.2.2.1).1,
    fun ρ t v hpt hρ => ?_⟩
  have hz := hball (FocalChart.sub_dist hpt)
  obtain ⟨hpt', -, hUK, hvol, -⟩ := hz.1 (norm_pos_iff.1 hpt.1) hpt.2.2.1
  have hnd : NondegPt T G t v :=
    ⟨uz T hn J (pu G) (t, v), fun l => (mem_Kker_iff _ _ _ _ _).2 (hUK l), by rw [tau3_eq_tri]; exact hvol⟩
  obtain ⟨Qg⟩ := exists_goodPt hn hG hsep hpt' hnd
  obtain ⟨D', g, g', ρ₁, ρ₁', hg, hg', hρ₁, hρ₁', hdet⟩ := hz.2 (norm_pos_iff.1 hpt.1) hpt.2.2.1
  have hbE := begood_of_gram hn hG hsep hpt' Qg D' l P Q (fun a => (hP a).2) (fun a => (hQ a).2) coef g g' ρ₁ ρ₁'
    hg hg' hρ₁ hρ₁' hdet
  have hρeq : ρ t v = Qg.ρ₀ := Qg.rho_eq hρ
  rw [← hρeq] at hbE
  exact secondForms_identity_good_trio T hUT hn3 Rsp G hG hsep hb4 ρ t v hpt' hρ hnd hbE

-- from P/S3/ChartHessGen.lean, `generic_package`, matched minimum replaced by a trio with the unitary bound
/-- at every point of a generic sub-chart: a good point, identity (2), and lifts with identity (1) -/
theorem generic_package_trio (hHol : HolFDeriv)
    (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G) (hsep : Sep G) (hb4 : bDs T = bEs T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v →
        G.Pt t v ∧ ∃ Q : GoodPt G T t v, Hess2 G T t v Q.ρ₀ ∧
          ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ j, vs j ∈ G.Kker T t v) ∧
            (∀ j, G.nu t v (vs j) = Pi.single j 1) ∧ Ident1 G T t v Q.ρ₀ vs := by
  have hn := hn3
  obtain ⟨c₂, hc₂, H⟩ := secondForms_identity_generic_trio T hUT hn3 Rsp G hG hsep hb4
  obtain ⟨J, c₁, hJ, hcard, hc₁, hcA⟩ := generic_block T hn
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun x hx hxρ => ?_⟩
  rw [MvPolynomial.eval_mul] at hx
  obtain ⟨δ₂, hδ₂, -, hlift⟩ := H x (right_ne_zero_of_mul hx) hxρ
  obtain ⟨δ₁, hδ₁, hPt₁, ρf, hρd, -, hρpt⟩ :=
    normalMaps_sub_trio hHol T hUT hn3 Rsp G hG hsep hn hJ hcard (projE' x) hxρ (hcA x (left_ne_zero_of_mul hx))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t v hpt => ?_⟩
  have hpt1 := sub_mono hpt (min_le_left δ₁ δ₂)
  have hpt2 := sub_mono hpt (min_le_right δ₁ δ₂)
  have hpt' := hPt₁ t v hpt1
  obtain ⟨hρ0, hi, hrel, -⟩ := hρpt t v hpt1
  obtain ⟨u0, hu0, hν0⟩ := hi (Pi.single 0 1)
  obtain ⟨u1, hu1, hν1⟩ := hi (Pi.single 1 1)
  obtain ⟨u2, hu2, hν2⟩ := hi (Pi.single 2 1)
  have hnd : NondegPt T G t v := by
    refine ⟨![u0, u1, u2], fun l => by fin_cases l <;> assumption, ?_⟩
    have := hrel u0 u1 hu1 u2 hu2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [this]
    show ρf t v * FocalChart.det3 (G.nu t v u0) (G.nu t v u1) (G.nu t v u2) ≠ 0
    rw [show G.nu t v u0 = Pi.single 0 1 from hν0, show G.nu t v u1 = Pi.single 1 1 from hν1,
      show G.nu t v u2 = Pi.single 2 1 from hν2, det3_eq, det3_basis, mul_one]; exact hρ0
  obtain ⟨Q⟩ := exists_goodPt hn hG hsep hpt' hnd
  have hρeq : ρf t v = Q.ρ₀ := Q.rho_eq hrel
  have hρd' : DifferentiableAt ℂ (fun v' => ρf t v') v := by
    have hmem : (t, v) ∈ Metric.ball (0 : ℂ) (G.sub (projE' x) δ₁).ε ×ˢ
        Metric.ball (G.sub (projE' x) δ₁).v₀ (G.sub (projE' x) δ₁).ρ :=
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hpt1.2.1, by rw [Metric.mem_ball, dist_eq_norm]; exact hpt1.2.2.2⟩
    have hopen : IsOpen (Metric.ball (0 : ℂ) (G.sub (projE' x) δ₁).ε ×ˢ
        Metric.ball (G.sub (projE' x) δ₁).v₀ (G.sub (projE' x) δ₁).ρ) := Metric.isOpen_ball.prod Metric.isOpen_ball
    have h1 := (hρd (t, v) hmem).differentiableAt (hopen.mem_nhds hmem)
    exact h1.comp v ((differentiableAt_const t).prodMk differentiableAt_id)
  have hρloc : ∀ᶠ v' in 𝓝 v, v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      DetRel G T t v' (ρf t v') := by
    filter_upwards [sub_pt_nhds hpt1] with v' hv' hE
    exact (hρpt t v' (hv' hE)).2.2.1
  have H2 := Q.hess2_planner hHol hn hG hsep hpt' hrel (fun v' => ρf t v') hρd' rfl hρloc
  rw [hρeq] at H2
  obtain ⟨vs, hvs, hνvs, h1⟩ := hlift (fun _ _ => Q.ρ₀) t v hpt2 Q.rel
  exact ⟨hpt', Q, H2, vs, hvs, hνvs, h1⟩

set_option maxHeartbeats 1600000 in

-- from P/S3/ChartHessGen.lean, `hessianIdentities_generic`, matched minimum replaced by a trio with the unitary bound
/-- **B3.7 `hessianIdentities`, corrected**: conclusion verbatim at every chart point of a sub-chart at
a generic base point (extra inputs: claim (4) as `bDs = bEs`, the library fact `HolFDeriv`) -/
theorem hessianIdentities_generic_trio (hHol : HolFDeriv)
    (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hb4 : bDs T = bEs T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, (∀ t v, (G.sub (projE' x) δ).Pt t v → G.Pt t v) ∧
      ∀ (ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ), (G.sub (projE' x) δ).Pt t v →
      (∀ p, ∀ h ∈ (G.sub (projE' x) δ).Kker T t v, ∀ l ∈ (G.sub (projE' x) δ).Kker T t v,
        tau3 T t p h l = ρ t v * FocalChart.det3 ((G.sub (projE' x) δ).nu t v p)
          ((G.sub (projE' x) δ).nu t v h) ((G.sub (projE' x) δ).nu t v l)) →
      ∀ (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ), (∀ j, vs j ∈ (G.sub (projE' x) δ).Kker T t v) →
      (∀ j, (G.sub (projE' x) δ).nu t v (vs j) = Pi.single j 1) →
      (∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
        (∀ j, (G.sub (projE' x) δ).Represents T t v (ρ t v) (vs j) (A j)) →
        ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ onList i → q ∈ onList i → ∀ j k,
          (G.sub (projE' x) δ).ωth T t v (ρ t v) (A j p) (A k q) =
            -(G.sub (projE' x) δ).ωth T t v (ρ t v) (A k p) (A j q)) →
      let Θ : (Idx m₁ m₂ m₃ → ℂ) → (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ :=
        fun z p i => (G.sub (projE' x) δ).Theta t v (ρ t v) i z p
      -- (2)
      (∀ h ∈ (G.sub (projE' x) δ).Kker T t v, ∀ l ∈ (G.sub (projE' x) δ).Kker T t v, ∀ Ah Al,
        (G.sub (projE' x) δ).Represents T t v (ρ t v) h Ah → (G.sub (projE' x) δ).Represents T t v (ρ t v) l Al →
        ∀ z ∈ (G.sub (projE' x) δ).Ttan t v, ∀ p ∈ (G.sub (projE' x) δ).Ttan t v,
          (G.sub (projE' x) δ).ωth T t v (ρ t v) (Ah (Al z) - Al (Ah z)) p =
            FocalChart.det3 ((G.sub (projE' x) δ).nu t v h) ((G.sub (projE' x) δ).nu t v l) (Θ z p)) ∧
      -- (3)
      ∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
        (∀ j, (G.sub (projE' x) δ).Represents T t v (ρ t v) (vs j) (A j)) →
        ∀ i j k : Fin 3, j = i + 1 → k = i + 2 →
          let Bi := A j ∘ₗ A k - A k ∘ₗ A j
          (∀ p, Θ (fun a => if listOf a = i then vs j a else 0) p i = 0) ∧
          (∀ p, Θ (fun a => if listOf a = i then vs k a else 0) p i = 0) ∧
          (∀ z p, (G.sub (projE' x) δ).ωth T t v (ρ t v) ((A j ∘ₗ Bi - Bi ∘ₗ A j) z) p = 0) ∧
          (∀ z p, (G.sub (projE' x) δ).ωth T t v (ρ t v) ((A k ∘ₗ Bi - Bi ∘ₗ A k) z) p = 0) ∧
          ∃ n : ℕ, ∀ z, (Bi ^ n) z ∈ (G.sub (projE' x) δ).Kker T t v := by
  have hn := hn3
  obtain ⟨c, hc, Hp⟩ := generic_package_trio hHol T hUT hn3 Rsp G hG hsep hb4
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, Hδ⟩ := Hp x hx hxρ
  refine ⟨δ, hδ, fun t v hpt => (Hδ t v hpt).1, fun ρ t v hpt hρ vs hvs hνvs h1 => ?_⟩
  obtain ⟨hpt', Q, H2, -, -, -, -⟩ := Hδ t v hpt
  have hρeq : ρ t v = Q.ρ₀ := Q.rho_eq hρ
  -- the first identity at nearby points, for `NBKill`
  have NB : ∀ i, NBKill G T t v i := fun i => by
    filter_upwards [sub_pt_nhds hpt] with v' hv' hE g hg hgi p
    obtain ⟨hpt'', Q', H2', vs', hvs', hνvs', h1'⟩ := Hδ t v' (hv' hE)
    have := Q'.theta_kill hn hG hsep hpt'' H2' hvs' hνvs' h1' i hg hgi p
    rw [FocalChart.Theta] at this
    exact (mul_eq_zero.1 this).resolve_left Q'.hρ0
  show Hess2 G T t v (ρ t v) ∧ _
  rw [hρeq] at h1 ⊢
  refine ⟨H2, fun A hA i j k hj hk => ?_⟩
  have h1' : Ident1 G T t v Q.ρ₀ vs := h1
  obtain ⟨F1, F2⟩ := Q.first_identity hn hG hsep hpt' H2 hvs hνvs h1' A hA i j k hj hk
  obtain ⟨hij, hik, -⟩ := GoodPt.tri_ne hj hk
  subst hj hk
  have S1 := Q.second_identity hHol hn hG hsep hpt' H2 hvs hνvs A hA i hij.symm (NB i)
  have S2 := Q.second_identity hHol hn hG hsep hpt' H2 hvs hνvs A hA i hik.symm (NB i)
  refine ⟨F1, F2, S1, S2, ?_⟩
  have hXK := fun k hk => Q.rep_K (hvs (i + 1)) (hA (i + 1)) (k := k) hk
  have hYK := fun k hk => Q.rep_K (hvs (i + 2)) (hA (i + 2)) (k := k) hk
  obtain ⟨n, hn'⟩ := commutator_nilpotent_mod (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin) (A (i + 1)) (A (i + 2))
    (fun k hk => hXK k hk) (fun k hk => hYK k hk) (fun z => (Q.rad _).1 (S1 z)) (fun z => (Q.rad _).1 (S2 z))
  exact ⟨n, fun z => hn' z⟩

end S3

namespace Circle.QD

variable {m₁ m₂ m₃ : ℕ}

/-- **kernel split on generic sub-charts at the quarter** (`kernelSplit_generic`) -/
theorem quarter_kernelSplit_generic (QM : QuarterModel m₁ m₂ m₃) :
    type_of% (S3.kernelSplit_generic_trio QM.T (QA.quarterUnitaryRankBound QM) (quarter_nonempty3 QM)) :=
  S3.kernelSplit_generic_trio QM.T (QA.quarterUnitaryRankBound QM) (quarter_nonempty3 QM)

/-- **kernel structure on generic sub-charts at the quarter** (`kernelStructure_generic`) -/
theorem quarter_kernelStructure_generic (QM : QuarterModel m₁ m₂ m₃) :
    type_of% (S3.kernelStructure_generic_trio QM.T (QA.quarterUnitaryRankBound QM) (quarter_nonempty3 QM)) :=
  S3.kernelStructure_generic_trio QM.T (QA.quarterUnitaryRankBound QM) (quarter_nonempty3 QM)

/-- **B3.5 on generic sub-charts at the quarter** (`normalMaps_generic`) -/
theorem quarter_normalMaps_generic (hHol : S3.HolFDeriv) (QM : QuarterModel m₁ m₂ m₃) :
    type_of% (S3.normalMaps_generic_trio hHol QM.T (QA.quarterUnitaryRankBound QM) (quarter_nonempty3 QM)) :=
  S3.normalMaps_generic_trio hHol QM.T (QA.quarterUnitaryRankBound QM) (quarter_nonempty3 QM)

/-- **B3.6 on generic sub-charts at the quarter** (`secondForms_identity_generic`, `b_D = b_E` by Q16) -/
theorem quarter_secondForms_generic (QM : QuarterModel m₁ m₂ m₃) :
    type_of% (fun Rsp G hG hsep => S3.secondForms_identity_generic_trio QM.T (QA.quarterUnitaryRankBound QM)
      (quarter_nonempty3 QM) Rsp G hG hsep (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM)) :=
  fun Rsp G hG hsep => S3.secondForms_identity_generic_trio QM.T (QA.quarterUnitaryRankBound QM)
    (quarter_nonempty3 QM) Rsp G hG hsep (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM)

/-- **B3.7 on generic sub-charts at the quarter** (`hessianIdentities_generic`, `b_D = b_E` by Q16) -/
theorem quarter_hessianIdentities_generic (hHol : S3.HolFDeriv) (QM : QuarterModel m₁ m₂ m₃) :
    type_of% (fun Rsp G hG hsep => S3.hessianIdentities_generic_trio hHol QM.T (QA.quarterUnitaryRankBound QM)
      (quarter_nonempty3 QM) Rsp G hG hsep (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM)) :=
  fun Rsp G hG hsep => S3.hessianIdentities_generic_trio hHol QM.T (QA.quarterUnitaryRankBound QM)
    (quarter_nonempty3 QM) Rsp G hG hsep (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM)

end Circle.QD
