import P.S45.TanGraphLifts

/-!
# S45/TanGraphLiftsNd — the lifts of `ChartLifts` inside an open set of nondegenerate chart points

`chartLifts_aux` (TanGraphLifts.lean) builds the lifts on a ball `N` around a generic base point `(0, v₁)`;
`S3.local_nondeg` gives on the same ball that every chart point is nondegenerate (`S3.NondegPt`). So the chart
`ChartBaseAt` and the uniqueness clause of B3.16 at points (`S3.GPt.GraphPtUniqueNd`, at nondegenerate chart points)
live on ONE open set `O = N`.
-/

open Matrix Module Circle Fuchs Filter Topology S3

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

/-- **the lifts on an open set of nondegenerate chart points** (from the library fact `HolFDeriv`) -/
theorem chartLifts_nd_aux (hHol : HolFDeriv) (MM : MatchedMinimum m₁ m₂ m₃) (D : S3Data MM.T) :
    ∃ O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen O ∧
      (∀ t v, (t, v) ∈ O → D.G.Pt t v → NondegPt MM.T D.G t v) ∧ ChartLiftsIn MM D O := by
  classical
  have hn := nonempty3_of_MM MM
  have hG := D.hG
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block MM.T hn
  obtain ⟨x, hx, hxv⟩ : ∃ x, MvPolynomial.eval x c ≠ 0 ∧ ‖projE' x - D.G.v₀‖ < D.G.ρ := by
    have hd := dense_eval_ne_zero hc
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - D.G.v₀‖ < D.G.ρ} :=
      isOpen_lt (continuous_projE'.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨D.G.v₀, by
      show ‖projE' D.G.v₀ - D.G.v₀‖ < D.G.ρ
      rw [projE'_of_mem hG.1, sub_self, norm_zero]; exact hG.2.2.1⟩
    exact ⟨x, hx', hx⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  have hA₁ := hcA x hx
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), v₁) with hz₀def
  have hz₀ : z₀ ∈ box D.G := (mem_box_iff D.G z₀).2 ⟨by show ‖(0 : ℂ)‖ < D.G.ε; simpa using hG.2.1, hxv⟩
  have hΔ0 : blkF MM.T hn J D.G z₀ ≠ 0 := by
    show ((Mt MM.T hn z₀ (pu D.G z₀)).submatrix (jv J) (jv J)).det ≠ 0
    rw [Mt_zero_sub MM.T hn hJ]; exact hA₁
  have cden : ContinuousAt (denF MM.T hn J D.G) z₀ := (differentiableAt_denF hHol hn J hG hz₀).continuousAt
  have hden₀ : denF MM.T hn J D.G z₀ ≠ 0 := by
    rw [hz₀def, denF_zero hn hJ]; exact pow_ne_zero _ hΔ0
  have hboxev : ∀ᶠ z in 𝓝 z₀, z ∈ box D.G := (isOpen_box D.G).mem_nhds hz₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((local_nondeg hn hG hJ hcard hxv hA₁).and (hboxev.and (cden.eventually_ne hden₀)))
  have ht₁ : dist (((δ / 2 : ℝ) : ℂ), v₁) z₀ < δ := by
    rw [hz₀def, Prod.dist_eq, dist_self, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    rw [max_lt_iff]; constructor <;> linarith
  have ht₁0 : (((δ / 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  refine ⟨Metric.ball z₀ δ, Metric.isOpen_ball, ?_, ((δ / 2 : ℝ) : ℂ), v₁, ((hball ht₁).1 ht₁0 hv₁).1,
    Metric.ball z₀ δ, Metric.isOpen_ball, Metric.mem_ball.2 ht₁, subset_rfl, hLift MM.T hn J D.G, ?_, ?_⟩
  · intro t v htv hpt
    have hz' := hball (Metric.mem_ball.1 htv)
    obtain ⟨-, -, hK, h4, -⟩ := hz'.1 (norm_pos_iff.1 hpt.1) hpt.2.2.1
    exact ⟨_, fun l => (mem_Kker_iff _ _ _ _ _).2 (hK l), by rw [tau3_eq_tri]; exact h4⟩
  · intro j z hz
    have hz' := hball (Metric.mem_ball.1 hz)
    exact (differentiableAt_hLift hHol hn J hG hz'.2.1 hz'.2.2 j).differentiableWithinAt
  · intro tv htv hpt j
    have hz' := hball (Metric.mem_ball.1 htv)
    obtain ⟨-, -, hK, -⟩ := hz'.1 (norm_pos_iff.1 hpt.1) hpt.2.2.1
    exact ⟨hLift_mem MM.T hn J D.G j tv fun l => (mem_Kker_iff _ _ _ _ _).2 (hK l),
      nu_hLift MM.T hn J D.G j tv hz'.2.2⟩

/-- **the lifts on an open set of nondegenerate chart points**, no input -/
theorem chartLifts_nd (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) :
    ∃ O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen O ∧
      (∀ t v, (t, v) ∈ O → S3.G.Pt t v → NondegPt MM.T S3.G t v) ∧ ChartLiftsIn MM S3 O :=
  chartLifts_nd_aux (fun n f U hU hf => AlgBranch.holFDeriv n f U hU hf) MM S3

end TG

end S45

end Circle
