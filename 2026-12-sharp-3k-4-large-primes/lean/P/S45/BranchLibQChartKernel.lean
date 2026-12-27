import P.S45.BranchLibQBase
import P.S45.BranchLibQChartBasic

/-!
# B3.2 (i), (ii)–(v): `kernelStructure`, `kernelSplit` (w2-a6.tex Lemma `w2-normal`)

The initial formulation states both at **every** chart point. The source proves them for small
`t` and `y` near `y(t, v₀)` only. At a chart point where `τ(t)` vanishes on `K × K × K`, the conclusion (ii) of
`kernelSplit` fails, and nothing in `IsFocalChart` excludes such points. Proved here:

* `kernelStructure_dim`: the first conjunct, and the implication "tangent ⇒ kills `K × K`", at every chart point;
* `kernelStructure_nondeg`, `kernelSplit_nondeg`: conclusions, verbatim, at every chart point where
  `τ(t)(u₀, u₁, u₂) ≠ 0` for some `uᵢ ∈ K` (`hnd`);
* `local_nondeg`: such points fill a punctured neighbourhood of `(0, v₁)` for every `v₁` where the eliminated block
  at `t = 0` is nonsingular;
* `kernelStructure_generic`, `kernelSplit_generic`: for every focal chart there is a nonzero polynomial `c` such that
  for `c(x) ≠ 0` (base point `projE' x` in the chart) conclusions hold verbatim at every chart point of
  the sub-chart `G.sub_Q (projE' x) δ` (same chart function, smaller radii) for some `δ > 0`.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ}

/-- the sub-chart with base point `v₁` and radii `δ`: same chart function -/
def _root_.Circle.FocalChart.sub_Q (G : FocalChart m₁ m₂ m₃) (v₁ : Idx m₁ m₂ m₃ → ℂ) (δ : ℝ) : FocalChart m₁ m₂ m₃ :=
  ⟨v₁, δ, δ, G.p⟩

theorem _root_.Circle.FocalChart.sub_y_Q (G : FocalChart m₁ m₂ m₃) (v₁ : Idx m₁ m₂ m₃ → ℂ) (δ : ℝ) (t : ℂ)
    (v : Idx m₁ m₂ m₃ → ℂ) : (G.sub_Q v₁ δ).y t v = G.y t v := rfl

theorem _root_.Circle.FocalChart.sub_Kker_Q (G : FocalChart m₁ m₂ m₃) (v₁ : Idx m₁ m₂ m₃ → ℂ) (δ : ℝ) (T : Trio m₁ m₂ m₃)
    (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : (G.sub_Q v₁ δ).Kker T t v = G.Kker T t v := rfl

/-- points of a sub-chart are near its base point -/
theorem _root_.Circle.FocalChart.sub_dist_Q {G : FocalChart m₁ m₂ m₃} {v₁ : Idx m₁ m₂ m₃ → ℂ} {δ : ℝ} {t : ℂ}
    {v : Idx m₁ m₂ m₃ → ℂ} (h : (G.sub_Q v₁ δ).Pt t v) : dist (t, v) ((0 : ℂ), v₁) < δ := by
  obtain ⟨-, h1, -, h2⟩ := h
  rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]
  exact ⟨h1, h2⟩

/-! ### abstract: the splitting from normal data -/

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {y : V} {u : Fin 3 → V}

/-- `ν` as a linear map -/
def _root_.S3.NormalData.nuL_Q (D : NormalData τ y u) : V →ₗ[ℂ] V :=
  (Fintype.linearCombination ℂ u) ∘ₗ ((τ (u 0) (u 1) (u 2))⁻¹ • nrm τ u)

theorem _root_.S3.NormalData.nuL_apply_Q (D : NormalData τ y u) (d : V) : D.nuL_Q d = D.nu d := by
  simp only [NormalData.nuL_Q, LinearMap.comp_apply, LinearMap.smul_apply, Fintype.linearCombination_apply,
    NormalData.nu, uComb]

theorem _root_.S3.NormalData.uComb_inj_Q (D : NormalData τ y u) {a : Fin 3 → ℂ} (h : uComb u a = 0) : a = 0 := by
  have := D.alt.nrm_uComb_Q u a
  rw [h, map_zero] at this
  exact (smul_eq_zero.1 this.symm).resolve_left D.vol

theorem _root_.S3.NormalData.linearIndependent_Q (D : NormalData τ y u) : LinearIndependent ℂ u := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have := D.uComb_inj_Q (a := a) (by rw [uComb]; exact ha)
  exact fun l => congrFun this l

theorem _root_.S3.NormalData.cz_iff_Q (D : NormalData τ y u) (d : V) :
    (∀ h, τ y h = 0 → ∀ l, τ y l = 0 → τ d h l = 0) ↔ nrm τ u d = 0 := by
  constructor
  · intro H
    funext l
    fin_cases l
    · exact H _ (D.ker 1) _ (D.ker 2)
    · exact H _ (D.ker 2) _ (D.ker 0)
    · exact H _ (D.ker 0) _ (D.ker 1)
  · intro H h hh l hl
    exact D.tan d H h l hh hl

theorem _root_.S3.NormalData.mem_span_iff_Q (D : NormalData τ y u) (d : V) :
    d ∈ Submodule.span ℂ (Set.range u) ↔ ∃ a, d = uComb u a := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩

end Abstract

/-! ### at chart points -/

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

/-- **B3.2 (i)**, first conjunct and "tangent ⇒ kills `K × K`": at every chart point -/
theorem kernelStructure_dim (MM : TrioN m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ)
    (hpt : G.Pt t v) :
    Module.finrank ℂ (LinearMap.ker (MM.T.Lt t (G.y t v)).mulVecLin) =
        Fintype.card (Idx m₁ m₂ m₃) - twoK MM.T ∧
      ∀ d, (∃ w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
          d = fderiv ℂ (fun v' => G.y t v') v w) →
        ∀ h ∈ G.Kker MM.T t v, ∀ l ∈ G.Kker MM.T t v, tau3 MM.T t d h l = 0 := by
  have hn := nonempty3_of_MM MM
  refine ⟨finrank_Kker hG hpt, ?_⟩
  rintro d ⟨w, hw, rfl⟩ h hh l hl
  rw [fderiv_y_apply (differentiableAt_p hG (pt_mem_box G hpt)), tau3_eq_tri]
  exact chart_tangent_kills hn hG hpt hw ((mem_Kker_iff _ _ _ _ _).1 hh) ((mem_Kker_iff _ _ _ _ _).1 hl)

/-- the nondegeneracy hypothesis in terms -/
def NondegPt (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∃ u : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ l, u l ∈ G.Kker T t v) ∧ tau3 T t (u 0) (u 1) (u 2) ≠ 0

theorem normalData_of_nondegPt (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) {t : ℂ}
    {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v) (hnd : NondegPt T G t v) :
    ∃ u : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ l, u l ∈ G.Kker T t v) ∧
      ∃ D : NormalData (tri (T.tauExp t)) (G.y t v) u,
        ∀ d, nrm (tri (T.tauExp t)) u d = 0 ↔ d ∈ Tsp G t v := by
  obtain ⟨u, hu, hvol⟩ := hnd
  obtain ⟨D, hD⟩ := chart_normalData hn hG hpt (u := u) (fun l => (mem_Kker_iff _ _ _ _ _).1 (hu l))
    (by rw [← tau3_eq_tri]; exact hvol)
  exact ⟨u, hu, D, hD⟩

/-- **B3.2 (i)** at a nondegenerate chart point: conclusion, verbatim -/
theorem kernelStructure_nondeg (_hU : True) (MM : TrioN m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G)
    (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (hpt : G.Pt t v) (hnd : NondegPt MM.T G t v) :
    Module.finrank ℂ (LinearMap.ker (MM.T.Lt t (G.y t v)).mulVecLin) =
        Fintype.card (Idx m₁ m₂ m₃) - twoK MM.T ∧
      ∀ d, (∀ h ∈ G.Kker MM.T t v, ∀ l ∈ G.Kker MM.T t v, tau3 MM.T t d h l = 0) ↔
        ∃ w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
          d = fderiv ℂ (fun v' => G.y t v') v w := by
  have hn := nonempty3_of_MM MM
  obtain ⟨h1, h2⟩ := kernelStructure_dim MM Rsp G hG t v hpt
  refine ⟨h1, fun d => ⟨fun hC => ?_, h2 d⟩⟩
  obtain ⟨u, hu, D, hD⟩ := normalData_of_nondegPt hn hG hpt hnd
  have hN : nrm (tri (MM.T.tauExp t)) u d = 0 := by
    refine (D.cz_iff_Q d).1 fun h hh l hl => ?_
    rw [← tau3_eq_tri]
    exact hC h ((mem_Kker_iff _ _ _ _ _).2 hh) l ((mem_Kker_iff _ _ _ _ _).2 hl)
  obtain ⟨w, hw, rfl⟩ := (hD d).1 hN
  exact ⟨w, hw, (fderiv_y_apply (differentiableAt_p hG (pt_mem_box G hpt)) w).symm⟩

set_option maxHeartbeats 1000000 in
/-- **B3.2 (ii)–(v)** at a nondegenerate chart point: conclusion, verbatim -/
theorem kernelSplit_nondeg (_hU : True) (MM : TrioN m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G)
    (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (hpt : G.Pt t v) (hnd : NondegPt MM.T G t v) :
    let K := LinearMap.ker (MM.T.Lt t (G.y t v)).mulVecLin
    let Cz : (Idx m₁ m₂ m₃ → ℂ) → Prop := fun d => ∀ h ∈ K, ∀ l ∈ K, tau3 MM.T t d h l = 0
    ∃ (U : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (ν : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
      U ≤ K ∧ Module.finrank ℂ U = 3 ∧
      (∃ u₀ ∈ U, ∃ u₁ ∈ U, ∃ u₂ ∈ U, tau3 MM.T t u₀ u₁ u₂ ≠ 0) ∧ (∀ d ∈ U, Cz d → d = 0) ∧
      (∀ d, ν d ∈ U) ∧ (∀ d ∈ U, ν d = d) ∧
        (∀ d, ∀ h ∈ K, ∀ l ∈ K, tau3 MM.T t d h l = tau3 MM.T t (ν d) h l) ∧
      (∀ d ∈ U, d ∈ K → Cz d → d = 0) ∧ (∀ k ∈ K, ∃ h₀ ∈ K, Cz h₀ ∧ ∃ u ∈ U, k = h₀ + u) ∧
      (∀ h₀ ∈ K, Cz h₀ → ∀ k ∈ K, ∀ d, tau3 MM.T t h₀ k d = 0) ∧
      (∀ d, ∀ k₁ ∈ K, ∀ k₂ ∈ K, tau3 MM.T t d k₁ k₂ = tau3 MM.T t (ν d) (ν k₁) (ν k₂)) := by
  intro K Cz
  have hn := nonempty3_of_MM MM
  obtain ⟨u, -, D, -⟩ := normalData_of_nondegPt hn hG hpt hnd
  have hK : ∀ k, k ∈ K ↔ tri (MM.T.tauExp t) (G.y t v) k = 0 := fun k => mem_ker_iff _ _ _ _
  have hCz : ∀ d, Cz d ↔ nrm (tri (MM.T.tauExp t)) u d = 0 := by
    intro d
    rw [← D.cz_iff_Q d]
    constructor
    · intro H h hh l hl
      have := H h ((hK h).2 hh) l ((hK l).2 hl)
      rwa [tau3_eq_tri] at this
    · intro H h hh l hl
      rw [tau3_eq_tri]; exact H h ((hK h).1 hh) l ((hK l).1 hl)
  have hUmem : ∀ d, d ∈ Submodule.span ℂ (Set.range u) ↔ ∃ a, d = uComb u a := D.mem_span_iff_Q
  have hUK : Submodule.span ℂ (Set.range u) ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact (hK _).2 (D.ker l)
  have hUz : ∀ d ∈ Submodule.span ℂ (Set.range u), Cz d → d = 0 := by
    intro d hd hc
    obtain ⟨a, rfl⟩ := (hUmem d).1 hd
    rw [hCz, D.alt.nrm_uComb_Q] at hc
    rw [(smul_eq_zero.1 hc).resolve_left D.vol]
    simp [uComb]
  have hνU : ∀ d, D.nuL_Q d ∈ Submodule.span ℂ (Set.range u) := fun d => by
    rw [D.nuL_apply_Q]; exact (hUmem _).2 ⟨_, rfl⟩
  have hνK : ∀ d, D.nuL_Q d ∈ K := fun d => hUK (hνU d)
  have hνid : ∀ d ∈ Submodule.span ℂ (Set.range u), D.nuL_Q d = d := by
    intro d hd
    obtain ⟨a, rfl⟩ := (hUmem d).1 hd
    rw [D.nuL_apply_Q, NormalData.nu, D.alt.nrm_uComb_Q, smul_smul, inv_mul_cancel₀ D.vol, one_smul]
  have hsub : ∀ d, Cz (d - D.nuL_Q d) := fun d => by rw [hCz, D.nuL_apply_Q]; exact D.nrm_sub_nu d
  have hτsub : ∀ d, ∀ h ∈ K, ∀ l ∈ K, tau3 MM.T t d h l = tau3 MM.T t (D.nuL_Q d) h l := by
    intro d h hh l hl
    have := hsub d h hh l hl
    rw [tau3_eq_tri, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero] at this
    rw [tau3_eq_tri, tau3_eq_tri]; exact this
  have hkill : ∀ h₀ ∈ K, Cz h₀ → ∀ k ∈ K, ∀ d, tau3 MM.T t h₀ k d = 0 := by
    intro h₀ hh₀ hc k hk d
    rw [tau3_eq_tri]
    exact D.kill ((hK h₀).1 hh₀) ((hCz h₀).1 hc) ((hK k).1 hk) d
  have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range u)) = 3 := by
    rw [finrank_span_eq_card D.linearIndependent_Q, Fintype.card_fin]
  have hvol : ∃ u₀ ∈ Submodule.span ℂ (Set.range u), ∃ u₁ ∈ Submodule.span ℂ (Set.range u),
      ∃ u₂ ∈ Submodule.span ℂ (Set.range u), tau3 MM.T t u₀ u₁ u₂ ≠ 0 :=
    ⟨u 0, Submodule.subset_span ⟨0, rfl⟩, u 1, Submodule.subset_span ⟨1, rfl⟩,
      u 2, Submodule.subset_span ⟨2, rfl⟩, by rw [tau3_eq_tri]; exact D.vol⟩
  have hdec : ∀ k ∈ K, ∃ h₀ ∈ K, Cz h₀ ∧ ∃ u' ∈ Submodule.span ℂ (Set.range u), k = h₀ + u' :=
    fun k hk => ⟨k - D.nuL_Q k, K.sub_mem hk (hνK k), hsub k, D.nuL_Q k, hνU k, (sub_add_cancel k _).symm⟩
  have hdet : ∀ d, ∀ k₁ ∈ K, ∀ k₂ ∈ K,
      tau3 MM.T t d k₁ k₂ = tau3 MM.T t (D.nuL_Q d) (D.nuL_Q k₁) (D.nuL_Q k₂) := by
    intro d k₁ hk₁ k₂ hk₂
    have hA := alt3_tauExp MM.T t
    rw [hτsub d k₁ hk₁ k₂ hk₂]
    have e1 : tau3 MM.T t (D.nuL_Q d) k₁ k₂ = tau3 MM.T t (D.nuL_Q d) (D.nuL_Q k₁) k₂ := by
      have h0 := hkill _ (K.sub_mem hk₁ (hνK k₁)) (hsub k₁) k₂ hk₂ (D.nuL_Q d)
      rw [tau3_eq_tri, hA.cyc (D.nuL_Q d) (k₁ - D.nuL_Q k₁) k₂, map_sub, LinearMap.sub_apply] at h0
      rw [tau3_eq_tri, tau3_eq_tri]; exact sub_eq_zero.1 h0
    have e2 : tau3 MM.T t (D.nuL_Q d) (D.nuL_Q k₁) k₂ = tau3 MM.T t (D.nuL_Q d) (D.nuL_Q k₁) (D.nuL_Q k₂) := by
      have h0 := hkill _ (K.sub_mem hk₂ (hνK k₂)) (hsub k₂) (D.nuL_Q d) (hνK d) (D.nuL_Q k₁)
      rw [tau3_eq_tri, hA.cyc' (D.nuL_Q d) (D.nuL_Q k₁) (k₂ - D.nuL_Q k₂), map_sub] at h0
      rw [tau3_eq_tri, tau3_eq_tri]; exact sub_eq_zero.1 h0
    rw [e1, e2]
  exact ⟨Submodule.span ℂ (Set.range u), D.nuL_Q, hUK, hdim, hvol, hUz, hνU, hνid, hτsub,
    fun d hd _ hc => hUz d hd hc, hdec, hkill, hdet⟩

/-! ### nondegenerate points near a generic base point -/

/-- near `(0, v₁)`, `v₁` with nonsingular eliminated block at `t = 0`: chart points, kernel vectors `uz` with
`τ(uz₀, uz₁, uz₂) ≠ 0`, independent normal images of the `e_l` -/
theorem local_nondeg (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) {J : Finset (Idx m₁ m₂ m₃)}
    (hJ : AvoidsRep hn J) (hcard : J.card = twoK T) {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hv₁ρ : ‖v₁ - G.v₀‖ < G.ρ) (hA₁ : (blkA J (Nm T hn 0 v₁ 0)).det ≠ 0) :
    ∀ᶠ z in 𝓝 ((0 : ℂ), v₁), z.1 ≠ 0 → z.2 ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      G.Pt z.1 z.2 ∧ ((Mt T hn z (pu G z)).submatrix (jv J) (jv J)).det ≠ 0 ∧
      (∀ l, tri (T.tauExp z.1) (G.y z.1 z.2) (uz T hn J (pu G) z l) = 0) ∧
      tri (T.tauExp z.1) (uz T hn J (pu G) z 0) (uz T hn J (pu G) z 1) (uz T hn J (pu G) z 2) ≠ 0 ∧
      det3 (nrm (tri (T.tauExp z.1)) (uz T hn J (pu G) z) (eVec 0))
        (nrm (tri (T.tauExp z.1)) (uz T hn J (pu G) z) (eVec 1))
        (nrm (tri (T.tauExp z.1)) (uz T hn J (pu G) z) (eVec 2)) ≠ 0 := by
  classical
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), v₁)
  have hz₀ : z₀ ∈ box G := (mem_box_iff G z₀).2 ⟨by show ‖(0 : ℂ)‖ < G.ε; simpa using hG.2.1, hv₁ρ⟩
  have hpc : ContinuousAt (pu G) z₀ := (differentiableAt_pu hG hz₀).continuousAt
  have hpair : ContinuousAt (fun z => (z, pu G z)) z₀ := continuousAt_id.prodMk hpc
  set Δ := ((Mt T hn z₀ (pu G z₀)).submatrix (jv J) (jv J)).det with hΔdef
  have hΔ : Δ ≠ 0 := by rw [hΔdef, Mt_zero_sub T hn hJ]; exact hA₁
  have cdet := continuousAt_Mt_det (T := T) hn J hpc
  have ckv : ∀ e, ContinuousAt (fun z => kv T hn J z (pu G z) e) z₀ := fun e =>
    ContinuousAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => kv T hn J x.1 x.2 e)
      (f := fun z => (z, pu G z)) (contDiffAt_kv T hn J 0 e _).continuousAt hpair
  have cu : ∀ l, ContinuousAt (fun z => uz T hn J (pu G) z l) z₀ := fun l => ckv _
  have cfst : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => z.1) z₀ := continuousAt_fst
  have cvol : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      tri (T.tauExp z.1) (uz T hn J (pu G) z 0) (uz T hn J (pu G) z 1) (uz T hn J (pu G) z 2)) z₀ :=
    continuousAt_tri T cfst (cu 0) (cu 1) (cu 2)
  have cnrm : ∀ {x : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}, ContinuousAt x z₀ → ∀ m,
      ContinuousAt (fun z => nrm (tri (T.tauExp z.1)) (uz T hn J (pu G) z) (x z) m) z₀ := by
    intro x hx m
    fin_cases m
    · exact continuousAt_tri T cfst hx (cu 1) (cu 2)
    · exact continuousAt_tri T cfst hx (cu 2) (cu 0)
    · exact continuousAt_tri T cfst hx (cu 0) (cu 1)
  have hu0 : ∀ l, us (uz T hn J (pu G) z₀ l) = Δ • Pi.single l 1 := us_uz T hn hJ (pu G) z₀
  have hvol0 : tri (T.tauExp z₀.1) (uz T hn J (pu G) z₀ 0) (uz T hn J (pu G) z₀ 1)
      (uz T hn J (pu G) z₀ 2) ≠ 0 := by
    show tri (T.tauExp 0) _ _ _ ≠ 0
    rw [tauExp_zero, tri_Jform_eq hn, hu0, hu0, hu0]
    simpa [det3] using hΔ
  have hnrm0 : ∀ x, nrm (tri (T.tauExp z₀.1)) (uz T hn J (pu G) z₀) x = (Δ * Δ) • us x := fun x =>
    nrm_J T hn hu0 x
  have c3 : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
      det3 (nrm (tri (T.tauExp z.1)) (uz T hn J (pu G) z) (eVec 0))
        (nrm (tri (T.tauExp z.1)) (uz T hn J (pu G) z) (eVec 1))
        (nrm (tri (T.tauExp z.1)) (uz T hn J (pu G) z) (eVec 2))) z₀ := by
    have h := fun m k => cnrm (x := fun _ => (eVec m : Idx m₁ m₂ m₃ → ℂ)) continuousAt_const k
    simp only [det3]
    exact (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).add
      ((h 0 1).mul (((h 1 2).mul (h 2 0)).sub ((h 1 0).mul (h 2 2))))).add
      ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))))
  have h30 : det3 (nrm (tri (T.tauExp z₀.1)) (uz T hn J (pu G) z₀) (eVec 0))
      (nrm (tri (T.tauExp z₀.1)) (uz T hn J (pu G) z₀) (eVec 1))
      (nrm (tri (T.tauExp z₀.1)) (uz T hn J (pu G) z₀) (eVec 2)) ≠ 0 := by
    rw [hnrm0, hnrm0, hnrm0, us_eVec hn, us_eVec hn, us_eVec hn]
    simpa [det3] using hΔ
  filter_upwards [(isOpen_box G).mem_nhds hz₀, cdet.eventually_ne hΔ, cvol.eventually_ne hvol0,
    c3.eventually_ne h30] with z hzb hδz hvolz h3z ht hz
  have hpt := pt_of_box G hzb ht hz
  have hrank : (T.Lt z.1 (z.2 + z.1 • eOf (pu G z))).rank = J.card := (pt_rank hG hpt).trans hcard.symm
  exact ⟨hpt, hδz, fun l => kv_ker T hn hz ht hrank hδz _, hvolz, h3z⟩

/-- genericity: a polynomial `c ≠ 0` off which the base point has a nonsingular eliminated block -/
theorem generic_block (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) :
    ∃ (J : Finset (Idx m₁ m₂ m₃)) (c : MvPolynomial (Idx m₁ m₂ m₃) ℂ), AvoidsRep hn J ∧ J.card = twoK T ∧
      c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 → (blkA J (Nm T hn 0 (projE' x) 0)).det ≠ 0 :=
  exists_generic_J T hn

/-- nondegenerate chart points near a generic base point, as a sub-chart -/
theorem exists_sub_nondeg (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) {J : Finset (Idx m₁ m₂ m₃)}
    (hJ : AvoidsRep hn J) (hcard : J.card = twoK T) {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hv₁ρ : ‖v₁ - G.v₀‖ < G.ρ) (hA₁ : (blkA J (Nm T hn 0 v₁ 0)).det ≠ 0) :
    ∃ δ > 0, ∀ t v, (G.sub_Q v₁ δ).Pt t v → G.Pt t v ∧ NondegPt T G t v := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (local_nondeg hn hG hJ hcard hv₁ρ hA₁)
  refine ⟨δ, hδ, fun t v hpt => ?_⟩
  obtain ⟨h1, -, h3, h4, -⟩ := hball (FocalChart.sub_dist_Q hpt) (norm_pos_iff.1 hpt.1) hpt.2.2.1
  exact ⟨h1, _, fun l => (mem_Kker_iff _ _ _ _ _).2 (h3 l), by rw [tau3_eq_tri]; exact h4⟩

/-- **B3.2 (i), corrected**: verbatim on a sub-chart at a generic base point -/
theorem kernelStructure_generic (hU : True) (MM : TrioN m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub_Q (projE' x) δ).Pt t v → G.Pt t v ∧
        Module.finrank ℂ (LinearMap.ker (MM.T.Lt t ((G.sub_Q (projE' x) δ).y t v)).mulVecLin) =
            Fintype.card (Idx m₁ m₂ m₃) - twoK MM.T ∧
          ∀ d, (∀ h ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v, ∀ l ∈ (G.sub_Q (projE' x) δ).Kker MM.T t v,
              tau3 MM.T t d h l = 0) ↔
            ∃ w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
              d = fderiv ℂ (fun v' => (G.sub_Q (projE' x) δ).y t v') v w := by
  have hn := nonempty3_of_MM MM
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block MM.T hn
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_sub_nondeg hn hG hJ hcard hxρ (hcA x hx)
  exact ⟨δ, hδ, fun t v hpt => ⟨(h t v hpt).1,
    kernelStructure_nondeg hU MM Rsp G hG t v (h t v hpt).1 (h t v hpt).2⟩⟩

/-- **B3.2 (ii)–(v), corrected**: verbatim on a sub-chart at a generic base point -/
theorem kernelSplit_generic (hU : True) (MM : TrioN m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub_Q (projE' x) δ).Pt t v → G.Pt t v ∧
        let K := LinearMap.ker (MM.T.Lt t ((G.sub_Q (projE' x) δ).y t v)).mulVecLin
        let Cz : (Idx m₁ m₂ m₃ → ℂ) → Prop := fun d => ∀ h ∈ K, ∀ l ∈ K, tau3 MM.T t d h l = 0
        ∃ (U : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (ν : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
          U ≤ K ∧ Module.finrank ℂ U = 3 ∧
          (∃ u₀ ∈ U, ∃ u₁ ∈ U, ∃ u₂ ∈ U, tau3 MM.T t u₀ u₁ u₂ ≠ 0) ∧ (∀ d ∈ U, Cz d → d = 0) ∧
          (∀ d, ν d ∈ U) ∧ (∀ d ∈ U, ν d = d) ∧
            (∀ d, ∀ h ∈ K, ∀ l ∈ K, tau3 MM.T t d h l = tau3 MM.T t (ν d) h l) ∧
          (∀ d ∈ U, d ∈ K → Cz d → d = 0) ∧ (∀ k ∈ K, ∃ h₀ ∈ K, Cz h₀ ∧ ∃ u ∈ U, k = h₀ + u) ∧
          (∀ h₀ ∈ K, Cz h₀ → ∀ k ∈ K, ∀ d, tau3 MM.T t h₀ k d = 0) ∧
          (∀ d, ∀ k₁ ∈ K, ∀ k₂ ∈ K, tau3 MM.T t d k₁ k₂ = tau3 MM.T t (ν d) (ν k₁) (ν k₂)) := by
  have hn := nonempty3_of_MM MM
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block MM.T hn
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_sub_nondeg hn hG hJ hcard hxρ (hcA x hx)
  exact ⟨δ, hδ, fun t v hpt => ⟨(h t v hpt).1,
    kernelSplit_nondeg hU MM Rsp G hG t v (h t v hpt).1 (h t v hpt).2⟩⟩

end S3Q
