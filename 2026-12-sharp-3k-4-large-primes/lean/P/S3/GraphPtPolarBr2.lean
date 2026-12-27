import P.S3.GraphPtSeedSel

/-!
# S3/GraphPtPolarBr2 — the normal map of a focal chart at `t = 0`

`ν_i(t, v) h = u_i(h) + t · dG_i(t, v)(π_i h)` (`Circle.FocalChart.nu`), `dG_i = −∂_v p_i`. Since `p` is holomorphic on
the box `|t| < ε`, `|v − v₀| < ρ`, the partial derivative `∂_v p_i(t, v)` is locally bounded near `(0, v₁)` (Cauchy
estimate on complex lines; no several-variable regularity theorem is used), hence the term `t · dG_i` tends to `0`:

* `fderiv_p_bound`: the local bound of `∂_v p_i(t, v)` near `(0, v₁)`;
* `nu_tendsto`: `ν_i(t, v) h → u_i(h₁)` as `(t, v, h) → (0, v₁, h₁)` (full neighbourhood, `v₁` any point of the ball);
* `nu_sub_listSum_le`: the quantitative form `|ν_i(t, v) h − u_i(h)| ≤ M |t| ‖π_i h‖` near `(0, v₁)`;
* `NuLimit`, `nuLimit_of`: the limit along chart points, from `IsFocalChart` alone.
-/

open Circle Filter Topology Metric

noncomputable section

namespace S3.GPt

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

/-- **Cauchy estimate for the `v`-derivative of the chart function near `(0, v₁)`** -/
theorem fderiv_p_bound (hG : IsFocalChart T Rsp G) (v₁ : Idx m₁ m₂ m₃ → ℂ) (hv₁ : ‖v₁ - G.v₀‖ < G.ρ)
    (i : Fin 3) :
    ∃ r > 0, ∃ M : ℝ, ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ), ‖t‖ ≤ r → ‖v - v₁‖ ≤ r →
      ∀ w : Idx m₁ m₂ m₃ → ℂ, ‖fderiv ℂ (fun v' => G.p t v' i) v w‖ ≤ M * ‖w‖ := by
  obtain ⟨-, hε, -, hdiff, -⟩ := hG
  set B : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) := Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ with hB
  have hBo : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  set F : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun z => G.p z.1 z.2 i with hF
  have hFd : ∀ z ∈ B, DifferentiableAt ℂ F z := fun z hz =>
    (differentiableAt_pi.1 ((hdiff z hz).differentiableAt (hBo.mem_nhds hz))) i
  set r : ℝ := min (G.ε / 2) ((G.ρ - ‖v₁ - G.v₀‖) / 4) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hr1 : r < G.ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr2 : 2 * r < G.ρ - ‖v₁ - G.v₀‖ := by
    have : r ≤ (G.ρ - ‖v₁ - G.v₀‖) / 4 := min_le_right _ _
    linarith
  set K : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)) := Metric.closedBall 0 r ×ˢ Metric.closedBall v₁ (2 * r) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKB : K ⊆ B := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    simp only [mem_closedBall, dist_eq_norm, sub_zero] at ht hv
    refine ⟨by simpa [dist_eq_norm] using lt_of_le_of_lt ht hr1, ?_⟩
    simp only [mem_ball, dist_eq_norm]
    calc ‖v - G.v₀‖ = ‖(v - v₁) + (v₁ - G.v₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v - v₁‖ + ‖v₁ - G.v₀‖ := norm_add_le _ _
      _ < G.ρ := by linarith
  have hcont : ContinuousOn F K := fun z hz => (hFd z (hKB hz)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont
  -- unit vectors
  have hunit : ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ), ‖t‖ ≤ r → ‖v - v₁‖ ≤ r → ∀ w : Idx m₁ m₂ m₃ → ℂ, ‖w‖ ≤ 1 →
      ‖fderiv ℂ (fun v' => G.p t v' i) v w‖ ≤ C / r := by
    intro t v ht hv w hw
    have hmemK : ∀ ζ : ℂ, ζ ∈ Metric.closedBall (0 : ℂ) r → (t, v + ζ • w) ∈ K := by
      intro ζ hζ
      simp only [mem_closedBall, dist_eq_norm, sub_zero] at hζ
      refine ⟨by simpa [dist_eq_norm] using ht, ?_⟩
      simp only [mem_closedBall, dist_eq_norm]
      calc ‖v + ζ • w - v₁‖ = ‖(v - v₁) + ζ • w‖ := by congr 1; abel
        _ ≤ ‖v - v₁‖ + ‖ζ • w‖ := norm_add_le _ _
        _ ≤ r + r * 1 := by
            rw [norm_smul]
            exact add_le_add hv (mul_le_mul hζ hw (norm_nonneg _) hr0.le)
        _ = 2 * r := by ring
    set g : ℂ → ℂ := F ∘ (fun ζ : ℂ => ((t, v + ζ • w) : ℂ × (Idx m₁ m₂ m₃ → ℂ))) with hg
    have hgd : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, DifferentiableAt ℂ g ζ := fun ζ hζ => by
      have hin : DifferentiableAt ℂ (fun ζ : ℂ => ((t, v + ζ • w) : ℂ × (Idx m₁ m₂ m₃ → ℂ))) ζ :=
        (differentiableAt_const t).prodMk ((differentiableAt_const v).add (differentiableAt_id.smul_const w))
      exact DifferentiableAt.comp ζ (hFd (t, v + ζ • w) (hKB (hmemK ζ hζ))) hin
    have hdc : DiffContOnCl ℂ g (Metric.ball 0 r) :=
      ⟨fun ζ hζ => (hgd ζ (Metric.ball_subset_closedBall hζ)).differentiableWithinAt,
        fun ζ hζ => (hgd ζ (Metric.closure_ball_subset_closedBall hζ)).continuousAt.continuousWithinAt⟩
    have hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖g ζ‖ ≤ C := fun ζ hζ =>
      hC _ (hmemK ζ (Metric.sphere_subset_closedBall hζ))
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hdc hsph
    have h0K : (t, v) ∈ K := by simpa using hmemK 0 (Metric.mem_closedBall_self hr0.le)
    have hdv : DifferentiableAt ℂ (fun v' => F (t, v')) v :=
      (hFd _ (hKB h0K)).comp v ((differentiableAt_const _).prodMk differentiableAt_id)
    have hL := hdv.hasFDerivAt
    have hf : HasDerivAt (fun ζ : ℂ => v + ζ • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add v
    have hL' : HasFDerivAt (fun v' => F (t, v')) (fderiv ℂ (fun v' => F (t, v')) v)
        ((fun ζ : ℂ => v + ζ • w) 0) := by simpa using hL
    have hder : deriv g 0 = fderiv ℂ (fun v' => F (t, v')) v w := (hL'.comp_hasDerivAt 0 hf).deriv
    rw [hder] at hcauchy
    exact hcauchy
  refine ⟨r, hr0, C / r, fun t v ht hv w => ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  have hn : (‖w‖ : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]; exact hw
  have hu : ‖((‖w‖ : ℂ))⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hdec : w = (‖w‖ : ℂ) • ((‖w‖ : ℂ))⁻¹ • w := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have h1 := hunit t v ht hv _ hu
  calc ‖fderiv ℂ (fun v' => G.p t v' i) v w‖
      = ‖w‖ * ‖fderiv ℂ (fun v' => G.p t v' i) v (((‖w‖ : ℂ))⁻¹ • w)‖ := by
        conv_lhs => rw [hdec]
        rw [map_smul, norm_smul, Complex.norm_real, norm_norm]
    _ ≤ ‖w‖ * (C / r) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = C / r * ‖w‖ := mul_comm _ _

theorem continuous_listSum (i : Fin 3) :
    Continuous fun h : Idx m₁ m₂ m₃ → ℂ => listSum i h :=
  LinearMap.continuous_of_finiteDimensional (listSum i : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)

theorem continuous_projL (i : Fin 3) :
    Continuous fun h : Idx m₁ m₂ m₃ → ℂ => FocalChart.projL i h := by
  refine continuous_pi fun a => ?_
  simp only [FocalChart.projL]
  split_ifs
  · exact (continuous_apply a).sub (continuous_const.mul (continuous_listSum i))
  · exact continuous_const

/-- **quantitative form**: near `(0, v₁)`, `|ν_i(t, v) h − u_i(h)| ≤ M |t| ‖π_i h‖` -/
theorem nu_sub_listSum_le (hG : IsFocalChart T Rsp G) (v₁ : Idx m₁ m₂ m₃ → ℂ) (hv₁ : ‖v₁ - G.v₀‖ < G.ρ)
    (i : Fin 3) :
    ∃ r > 0, ∃ M : ℝ, ∀ (t : ℂ) (v h : Idx m₁ m₂ m₃ → ℂ), ‖t‖ ≤ r → ‖v - v₁‖ ≤ r →
      ‖G.nu t v h i - listSum i h‖ ≤ M * ‖t‖ * ‖FocalChart.projL i h‖ := by
  obtain ⟨r, hr, M, hM⟩ := fderiv_p_bound hG v₁ hv₁ i
  refine ⟨r, hr, M, fun t v h ht hv => ?_⟩
  have h1 := hM t v ht hv (FocalChart.projL i h)
  have e : G.nu t v h i - listSum i h = t * -(fderiv ℂ (fun v' => G.p t v' i) v (FocalChart.projL i h)) := by
    simp only [FocalChart.nu, FocalChart.dG, add_sub_cancel_left]; rfl
  rw [e, norm_mul, norm_neg]
  calc ‖t‖ * ‖fderiv ℂ (fun v' => G.p t v' i) v (FocalChart.projL i h)‖
      ≤ ‖t‖ * (M * ‖FocalChart.projL i h‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = M * ‖t‖ * ‖FocalChart.projL i h‖ := by ring

/-- **the normal map at `t = 0`**: `ν_i(t, v) h → u_i(h₁)` as `(t, v, h) → (0, v₁, h₁)`, `v₁` in the chart ball -/
theorem nu_tendsto (hG : IsFocalChart T Rsp G) (v₁ h₁ : Idx m₁ m₂ m₃ → ℂ) (hv₁ : ‖v₁ - G.v₀‖ < G.ρ)
    (i : Fin 3) :
    Tendsto (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => G.nu x.1 x.2.1 x.2.2 i)
      (𝓝 (0, v₁, h₁)) (𝓝 (listSum i h₁)) := by
  obtain ⟨r, hr, M, hM⟩ := nu_sub_listSum_le hG v₁ hv₁ i
  have hls : Tendsto (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => listSum i x.2.2)
      (𝓝 (0, v₁, h₁)) (𝓝 (listSum i h₁)) :=
    ((continuous_listSum i).comp (continuous_snd.comp continuous_snd)).tendsto (0, v₁, h₁)
  have hrem : Tendsto (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) =>
      G.nu x.1 x.2.1 x.2.2 i - listSum i x.2.2) (𝓝 (0, v₁, h₁)) (𝓝 0) := by
    have hac : Continuous fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) =>
        M * ‖x.1‖ * ‖FocalChart.projL i x.2.2‖ :=
      (continuous_const.mul continuous_fst.norm).mul
        ((continuous_projL i).comp (continuous_snd.comp continuous_snd)).norm
    have ha := hac.tendsto (0, v₁, h₁)
    simp only [norm_zero, mul_zero, zero_mul] at ha
    refine squeeze_zero_norm' ?_ ha
    have e1 : ∀ᶠ x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 (0, v₁, h₁),
        x.1 ∈ Metric.closedBall (0 : ℂ) r :=
      (continuous_fst.tendsto (0, v₁, h₁)).eventually (Metric.closedBall_mem_nhds 0 hr)
    have e2 : ∀ᶠ x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) in 𝓝 (0, v₁, h₁),
        x.2.1 ∈ Metric.closedBall v₁ r :=
      ((continuous_fst.comp continuous_snd).tendsto (0, v₁, h₁)).eventually (Metric.closedBall_mem_nhds v₁ hr)
    filter_upwards [e1, e2] with x hx1 hx2
    exact hM x.1 x.2.1 x.2.2 (by simpa [dist_eq_norm] using hx1) (by simpa [dist_eq_norm] using hx2)
  have := hrem.add hls
  simpa using this

/-- the limit of the normal map along chart points (the statement asked for) -/
def NuLimit (_T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∀ (v₁ h₁ : Idx m₁ m₂ m₃ → ℂ), ‖v₁ - G.v₀‖ < G.ρ → (∀ l, listSum l v₁ = 0) → ∀ i : Fin 3,
    Filter.Tendsto (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Idx m₁ m₂ m₃ → ℂ) => G.nu x.1 x.2.1 x.2.2 i)
      (nhdsWithin (0, v₁, h₁) {x | G.Pt x.1 x.2.1}) (nhds (listSum i h₁))

/-- **Lemma 2**: `NuLimit` holds for every focal chart (no factor, no sign; limit functional `listSum`) -/
theorem nuLimit_of (hG : IsFocalChart T Rsp G) : NuLimit T G := fun v₁ h₁ hv₁ _ i =>
  (nu_tendsto hG v₁ h₁ hv₁ i).mono_left nhdsWithin_le_nhds

end S3.GPt

#print axioms S3.GPt.fderiv_p_bound
#print axioms S3.GPt.nu_sub_listSum_le
#print axioms S3.GPt.nu_tendsto
#print axioms S3.GPt.nuLimit_of
