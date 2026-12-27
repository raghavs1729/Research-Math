import P.S45.ChartOneDefs

/-!
# S45/ChartOneCont — `ChartCont` on generic sub-charts (continuation of the lifts to `t = 0`)

Construction (the Cramer kernel vectors): with `J` a `2k`-block avoiding the representatives and nonsingular
at `(0, v₁)` (`generic_block`), `uz(z)_l = kv(z, p(z))(e_{rep l})` are holomorphic in `z = (t, v)` near `(0, v₁)`
(`differentiableAt_uz`), lie in `K = ker L_t(y)` at the nondegenerate chart points (`local_nondeg`), and have list
sums `u(uz(z)_l) = Δ(z) δ_l` with `Δ = blkF` the block minor (`us_uz`), nonzero near `(0, v₁)`. Then
`w_l = Δ⁻¹ uz_l` satisfies `ChartCont` (list sums `δ_l` at every point of the ball, in particular at `t = 0`).
-/

open MvPolynomial Filter Topology Matrix

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

theorem differentiableAt_blkF (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hG : IsFocalChart T Rsp G)
    {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) : DifferentiableAt ℂ (blkF T hn J G) z := by
  have hpair : DifferentiableAt ℂ (fun z => (z, pu G z)) z := differentiableAt_id.prodMk (differentiableAt_pu hG hz)
  have hM : ∀ i j, DifferentiableAt ℂ (fun z => Mt T hn z (pu G z) i j) z := fun i j =>
    DifferentiableAt.comp (g := fun x : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) => Mt T hn x.1 x.2 i j)
      (f := fun z => (z, pu G z)) z ((contDiff_Mt T hn 1 i j).differentiable one_ne_zero _) hpair
  unfold blkF
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_smul ?_ _
  classical
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => (hM (jv J (σ i)) (jv J i)).hasFDerivAt)).differentiableAt

theorem lsums_eq_us (h : Idx m₁ m₂ m₃ → ℂ) : lsums h = us h := rfl

/-- **`ChartCont` on generic sub-charts** -/
theorem chartCont_generic (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ w, ChartCont MM.T G (projE' x) δ w ∧
        ∀ t v, (G.sub (projE' x) δ).Pt t v → G.Pt t v := by
  classical
  have hn := nonempty3_of_MM MM
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block MM.T hn
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  set v₁ := projE' x
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), v₁) with hz₀def
  have hz₀ : z₀ ∈ box G := (mem_box_iff G z₀).2 ⟨by show ‖(0 : ℂ)‖ < G.ε; simpa using hG.2.1, hxρ⟩
  have hΔ0 : blkF MM.T hn J G z₀ ≠ 0 := by
    show ((Mt MM.T hn z₀ (pu G z₀)).submatrix (jv J) (jv J)).det ≠ 0
    rw [Mt_zero_sub MM.T hn hJ]; exact hcA x hx
  have cΔ : ContinuousAt (blkF MM.T hn J G) z₀ := (differentiableAt_blkF hn J hG hz₀).continuousAt
  have hbox : ∀ᶠ z in 𝓝 z₀, z ∈ box G := (isOpen_box G).mem_nhds hz₀
  have hev := (local_nondeg hn hG hJ hcard hxρ (hcA x hx)).and (hbox.and (cΔ.eventually_ne hΔ0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) δ ×ˢ Metric.ball v₁ δ, dist z z₀ < δ := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨ht, hv⟩
  set w : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → Idx m₁ m₂ m₃ → ℂ := fun z l =>
    (blkF MM.T hn J G z)⁻¹ • uz MM.T hn J (pu G) z l with hw
  have hPt : ∀ t v, (G.sub v₁ δ).Pt t v → G.Pt t v := fun t v hpt =>
    ((hball (FocalChart.sub_dist hpt)).1 (norm_pos_iff.1 hpt.1) hpt.2.2.1).1
  refine ⟨δ, w, ⟨hδ, fun l => ?_, fun t v hpt l => ?_, fun v hv l => ?_⟩, hPt⟩
  · intro z hz
    have hz' := hball (hmem z hz)
    exact (((differentiableAt_blkF hn J hG hz'.2.1).inv hz'.2.2).smul
      (differentiableAt_uz hn J hG hz'.2.1 l)).differentiableWithinAt
  · have hz := hball (FocalChart.sub_dist hpt)
    obtain ⟨-, -, hUK, -, -⟩ := hz.1 (norm_pos_iff.1 hpt.1) hpt.2.2.1
    rw [mem_Kker_iff]
    show tri (MM.T.tauExp t) (G.y t v) ((blkF MM.T hn J G (t, v))⁻¹ • uz MM.T hn J (pu G) (t, v) l) = 0
    rw [map_smul]
    have h := hUK l
    simp only at h
    rw [h, smul_zero]
  · have hz := hball (hmem (0, v) ⟨by simpa using hδ, by simpa [dist_eq_norm] using hv⟩)
    rw [lsums_eq_us]
    show us ((blkF MM.T hn J G (0, v))⁻¹ • uz MM.T hn J (pu G) (0, v) l) = _
    have e : us ((blkF MM.T hn J G (0, v))⁻¹ • uz MM.T hn J (pu G) (0, v) l) =
        (blkF MM.T hn J G (0, v))⁻¹ • us (uz MM.T hn J (pu G) (0, v) l) := by
      funext i; simp [us, map_smul]
    rw [e, us_uz MM.T hn hJ]
    show (blkF MM.T hn J G (0, v))⁻¹ • (blkF MM.T hn J G (0, v) • Pi.single l 1) = _
    rw [smul_smul, inv_mul_cancel₀ hz.2.2, one_smul]

end S45

end Circle
