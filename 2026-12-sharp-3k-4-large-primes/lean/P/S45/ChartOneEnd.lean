import P.S45.ChartOneCont

/-!
# S45/ChartOneEnd — the end points `v + Σ a_l w_l(0, v)` of the chart curves fill an open set

`exists_endpoint`: given holomorphic `W_l` near `v₁ ∈ E` with list sums `u(W_l(v₁)) = δ_l` (the lifts at `t = 0`,
`ChartCont`), every nonzero polynomial `c` is nonzero at some end point `v + Σ a_l W_l(v)`, `v ∈ E` arbitrarily close
to `v₁`, `a ∈ ℂ³`. Proof: `Ψ(x) = π_E x + Σ_l u_l(x) W_l(π_E x)` has invertible strict derivative
`δ ↦ π_E δ + Σ_l u_l(δ) W_l(v₁)` at `v₁` (`W` is `C¹` by `HolFDeriv`), so it maps neighbourhoods of `v₁` onto
neighbourhoods of `v₁` (inverse function theorem, `HasStrictFDerivAt.map_nhds_eq_of_equiv`), and the nonvanishing
set of `c` is dense (`S3.dense_eval_ne_zero`).
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ}

/-- list sums as continuous linear maps -/
def lsumL (l : Fin 3) : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)

theorem lsumL_apply (l : Fin 3) (x : Idx m₁ m₂ m₃ → ℂ) : lsumL l x = listSum l x := rfl

/-- a holomorphic map on a ball with `HolFDeriv` is `C¹` at the centre -/
theorem contDiffAt_one_of_diffOn (hHol : HolFDeriv) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [FiniteDimensional ℂ E'] {ι : Type*} [Fintype ι] {W : E' → ι → ℂ} {x₀ : E'} {δ : ℝ} (hδ : 0 < δ)
    (hW : DifferentiableOn ℂ W (Metric.ball x₀ δ)) : ContDiffAt ℂ 1 W x₀ := by
  rw [contDiffAt_pi]
  intro b
  have hg : DifferentiableOn ℂ (fun x => W x b) (Metric.ball x₀ δ) := fun x hx =>
    (differentiableAt_pi.1 ((hW x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)) b).differentiableWithinAt
  have hg' := differentiableOn_fderiv hHol Metric.isOpen_ball hg
  rw [contDiffAt_one_iff]
  refine ⟨fderiv ℂ (fun x => W x b), Metric.ball x₀ δ, Metric.ball_mem_nhds x₀ hδ, hg'.continuousOn, fun x hx => ?_⟩
  exact ((hg x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasFDerivAt

/-- **the end points fill an open set** -/
theorem exists_endpoint (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) {v₁ : Idx m₁ m₂ m₃ → ℂ}
    (hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {δ : ℝ} (hδ : 0 < δ)
    (W : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ)
    (hWd : ∀ l, DifferentiableOn ℂ (W l) (Metric.ball v₁ δ)) (hWs : ∀ l, lsums (W l v₁) = Pi.single l 1)
    {c : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc : c ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - v₁‖ < η ∧
      ∃ a : Fin 3 → ℂ, MvPolynomial.eval (v + ∑ l, a l • W l v) c ≠ 0 := by
  classical
  have hpv : piE v₁ = v₁ := piE_of_mem hv₁
  have hu0 : ∀ l, listSum l v₁ = 0 := fun l => (Submodule.mem_iInf _).mp hv₁ l
  -- strict derivatives
  have hWst : ∀ l, HasStrictFDerivAt (W l) (fderiv ℂ (W l) v₁) v₁ := fun l =>
    (contDiffAt_one_of_diffOn hHol hδ (hWd l)).hasStrictFDerivAt
      ((hWd l v₁ (Metric.mem_ball_self hδ)).differentiableAt (Metric.ball_mem_nhds v₁ hδ)).hasFDerivAt one_ne_zero
  have hWc : ∀ l, HasStrictFDerivAt (fun x => W l (piE x)) ((fderiv ℂ (W l) v₁).comp piE) v₁ := fun l => by
    have h : HasStrictFDerivAt (W l) (fderiv ℂ (W l) v₁) (piE v₁) := by rw [hpv]; exact hWst l
    exact h.comp v₁ piE.hasStrictFDerivAt
  have hterm : ∀ l, HasStrictFDerivAt (fun x => listSum l x • W l (piE x))
      (listSum l v₁ • (fderiv ℂ (W l) v₁).comp piE + (lsumL l).smulRight (W l (piE v₁))) v₁ := fun l =>
    (lsumL l).hasStrictFDerivAt.smul (hWc l)
  set Ψ : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun x => piE x + ∑ l, listSum l x • W l (piE x)
  set Φ' : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] Idx m₁ m₂ m₃ → ℂ := piE + ∑ l : Fin 3,
    (listSum l v₁ • (fderiv ℂ (W l) v₁).comp piE + (lsumL l).smulRight (W l (piE v₁)))
  have hΨ : HasStrictFDerivAt Ψ Φ' v₁ := by
    have hs := HasStrictFDerivAt.sum (u := Finset.univ) (fun l _ => hterm l)
    have := piE.hasStrictFDerivAt.add hs
    convert this using 1
    funext x
    simp [Ψ, Finset.sum_apply]
  have hΦ' : ∀ d, Φ' d = piE d + ∑ l, listSum l d • W l v₁ := by
    intro d
    simp [Φ', hu0, hpv, lsumL_apply]
  -- `Φ'` is injective
  have hinj : Function.Injective (Φ' : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] Idx m₁ m₂ m₃ → ℂ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have hd' : Φ' d = 0 := hd
    rw [hΦ'] at hd'
    have hus : ∀ i, listSum i d = 0 := by
      intro i
      have h1 := congrArg (listSum i) hd'
      rw [map_add, map_sum, map_zero] at h1
      have h2 : listSum i (piE d) = 0 := (Submodule.mem_iInf _).mp (piE_mem hn d) i
      have h3 : ∀ l, listSum i (listSum l d • W l v₁) = listSum l d * (if i = l then 1 else 0) := by
        intro l
        rw [map_smul, smul_eq_mul]
        have := congrFun (hWs l) i
        simp only [lsums] at this
        rw [this, Pi.single_apply]
      simp only [h2, h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        zero_add] at h1
      exact h1
    have hpd : piE d = d := by
      rw [piE_apply]
      have : (fun l => listSum l d) = 0 := funext hus
      rw [this]; simp [eOf]
    rw [hpd] at hd'
    simpa [hus] using hd'
  have hker : LinearMap.ker (Φ' : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] _) = ⊥ := LinearMap.ker_eq_bot.2 (by exact hinj)
  have hran : LinearMap.range (Φ' : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] _) = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 (by exact hinj))
  set e := ContinuousLinearEquiv.ofBijective Φ' hker hran
  have hΨe : HasStrictFDerivAt Ψ (e : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] _) v₁ := by
    rw [ContinuousLinearEquiv.coe_ofBijective]; exact hΨ
  have hmap := hΨe.map_nhds_eq_of_equiv
  have hΨv : Ψ v₁ = v₁ := by simp [Ψ, hpv, hu0]
  rw [hΨv] at hmap
  -- a preimage of a small ball under `π_E`
  have hS : piE ⁻¹' Metric.ball v₁ η ∈ 𝓝 v₁ := by
    have := piE.continuous.continuousAt (x := v₁) |>.preimage_mem_nhds (t := Metric.ball v₁ η) (by
      rw [hpv]; exact Metric.ball_mem_nhds v₁ hη)
    exact this
  have hIm : Ψ '' (piE ⁻¹' Metric.ball v₁ η) ∈ 𝓝 v₁ := by
    rw [← hmap]; exact Filter.image_mem_map hS
  obtain ⟨O, hOsub, hOopen, hvO⟩ := mem_nhds_iff.1 hIm
  obtain ⟨y, hyO, hyc⟩ := (dense_eval_ne_zero hc).inter_open_nonempty O hOopen ⟨v₁, hvO⟩
  obtain ⟨x, hx, rfl⟩ := hOsub hyO
  refine ⟨piE x, piE_mem hn x, by simpa [dist_eq_norm] using hx, fun l => listSum l x, ?_⟩
  exact hyc

end S45

end Circle
