import P.S3.Graph16Chart
import P.S3.ChartNormalGen

/-!
# S3/Graph16Nu — `ν → listSum` as `t → 0`

With the library fact `HolFDeriv` (named hypothesis), the partial derivative `dG(t, v)` of the chart is continuous
on the chart domain (`dG_continuousAt`), so `ν(t, v)(z) = listSum z + t dG(t,v)(π z)` tends to `listSum z₁` at
`(0, v₁, z₁)` (`nu_tendsto`).
-/

open Matrix MvPolynomial Circle Filter Topology

noncomputable section

namespace S3.G16

variable {m₁ m₂ m₃ : ℕ}

theorem dG_continuousAt (hHol : S3.HolFDeriv) {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T Rsp G) {v₁ : Idx m₁ m₂ m₃ → ℂ} (hv₁ : ‖v₁ - G.v₀‖ < G.ρ)
    (i : Fin 3) :
    ContinuousAt (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.dG tv.1 tv.2 i) (0, v₁) := by
  obtain ⟨-, hε, -, hdiff, -⟩ := hG
  set U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) := Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ
  have hU : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  set f : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun tv => G.p tv.1 tv.2 i
  have hf : DifferentiableOn ℂ f U :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).differentiable.comp_differentiableOn hdiff)
  have hmem : ((0 : ℂ), v₁) ∈ U := ⟨Metric.mem_ball_self hε, by rw [Metric.mem_ball, dist_eq_norm]; exact hv₁⟩
  have hcont : ContinuousAt (fderiv ℂ f) (0, v₁) :=
    ((S3.differentiableOn_fderiv hHol hU hf).continuousOn).continuousAt (hU.mem_nhds hmem)
  have heq : ∀ᶠ tv in 𝓝 ((0 : ℂ), v₁), G.dG tv.1 tv.2 i =
      -(fderiv ℂ f tv).comp (ContinuousLinearMap.inr ℂ ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
    filter_upwards [hU.mem_nhds hmem] with tv htv
    have hfd : DifferentiableAt ℂ f (tv.1, tv.2) := hf.differentiableAt (hU.mem_nhds htv)
    have hcomp : (fun v' => G.p tv.1 v' i) = f ∘ fun v' => (tv.1, v') := rfl
    simp only [FocalChart.dG]
    rw [hcomp, fderiv_comp _ hfd (hasFDerivAt_prodMk_right tv.1 tv.2).differentiableAt,
      (hasFDerivAt_prodMk_right tv.1 tv.2).fderiv]
  refine ContinuousAt.congr ?_ (heq.mono fun tv h => h.symm)
  exact (((ContinuousLinearMap.compL ℂ (Idx m₁ m₂ m₃ → ℂ) (ℂ × (Idx m₁ m₂ m₃ → ℂ)) ℂ).flip
    (ContinuousLinearMap.inr ℂ ℂ (Idx m₁ m₂ m₃ → ℂ))).continuous.continuousAt.comp hcont).neg

theorem listSum_continuous (i : Fin 3) :
    Continuous fun z : Idx m₁ m₂ m₃ → ℂ => listSum i z := by
  simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk]
  exact continuous_finsetSum _ fun v _ => continuous_apply v

theorem projL_continuous (i : Fin 3) : Continuous (FocalChart.projL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) i) := by
  apply continuous_pi; intro a
  simp only [FocalChart.projL]
  split_ifs
  · exact (continuous_apply a).sub (continuous_const.mul (listSum_continuous i))
  · exact continuous_const

/-- **`ν → listSum` as `t → 0`** -/
theorem nu_tendsto (hHol : S3.HolFDeriv) {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T Rsp G) {v₁ : Idx m₁ m₂ m₃ → ℂ} (hv₁ : ‖v₁ - G.v₀‖ < G.ρ)
    (z₁ : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) :
    Tendsto (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => G.nu x.1 x.2.1 x.2.2 i)
      (𝓝 (0, v₁, z₁)) (𝓝 (listSum i z₁)) := by
  have hd := dG_continuousAt hHol hG hv₁ i
  have h1 : ContinuousAt (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => G.dG x.1 x.2.1 i)
      (0, v₁, z₁) :=
    ContinuousAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.dG tv.1 tv.2 i)
      (f := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => (x.1, x.2.1)) (x := (0, v₁, z₁)) hd
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt)
  have h2 : ContinuousAt (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) =>
      G.dG x.1 x.2.1 i (FocalChart.projL i x.2.2)) (0, v₁, z₁) :=
    h1.clm_apply ((projL_continuous i).comp (continuous_snd.comp continuous_snd)).continuousAt
  have h3 : ContinuousAt (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => G.nu x.1 x.2.1 x.2.2 i)
      (0, v₁, z₁) := by
    simp only [FocalChart.nu]
    exact ((listSum_continuous i).comp (continuous_snd.comp continuous_snd)).continuousAt.add
      (continuous_fst.continuousAt.mul h2)
  have := h3.tendsto
  simpa [FocalChart.nu] using this

end S3.G16
