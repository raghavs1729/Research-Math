import P.S3.ChartKernel

/-!
# S3/NondegOpen — an open set of chart parameters on which `NondegPt` holds

From `generic_block` and `exists_sub_nondeg` (ChartKernel.lean): near a generic base point `v₁ = projE' x` close to
`v₀`, every chart point `(t, v)` with `‖t‖ < δ`, `‖v − v₁‖ < δ` is nondegenerate; the open set contains chart points.
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

theorem exists_open_nondeg (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) :
    ∃ O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen O ∧ (∃ tv ∈ O, G.Pt tv.1 tv.2) ∧
      ∀ t v, (t, v) ∈ O → G.Pt t v → NondegPt T G t v := by
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block T hn
  have hv₀ := hG.1
  have hε := hG.2.1
  have hρ := hG.2.2.1
  obtain ⟨x, hx, hxv⟩ : ∃ x, MvPolynomial.eval x c ≠ 0 ∧ ‖projE' x - G.v₀‖ < G.ρ := by
    have hd := dense_eval_ne_zero hc
    have hcont : Continuous (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) := by
      have : (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) = fun x => projZ ℂ *ᵥ x := funext projE'_eq_projZ
      rw [this]; exact continuous_const.matrix_mulVec continuous_id
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} :=
      isOpen_lt (hcont.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨G.v₀, by
      show ‖projE' G.v₀ - G.v₀‖ < G.ρ
      rw [projE'_of_mem hv₀, sub_self, norm_zero]; exact hρ⟩
    exact ⟨x, hx', hx⟩
  set v₁ := projE' x with hv₁def
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  obtain ⟨δ, hδ, H⟩ := exists_sub_nondeg hn hG hJ hcard hxv (hcA x hx)
  refine ⟨{tv | ‖tv.1‖ < δ ∧ ‖tv.2 - v₁‖ < δ}, ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const)
  · have hm : 0 < min δ G.ε := lt_min hδ hε
    have hnorm : ‖(((min δ G.ε / 2 : ℝ)) : ℂ)‖ = min δ G.ε / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    refine ⟨(((min δ G.ε / 2 : ℝ) : ℂ), v₁), ⟨?_, ?_⟩, ?_, ?_, hv₁, hxv⟩
    · show ‖(((min δ G.ε / 2 : ℝ)) : ℂ)‖ < δ
      rw [hnorm]; linarith [min_le_left δ G.ε]
    · show ‖v₁ - v₁‖ < δ
      rw [sub_self, norm_zero]; exact hδ
    · show 0 < ‖(((min δ G.ε / 2 : ℝ)) : ℂ)‖
      rw [hnorm]; linarith
    · show ‖(((min δ G.ε / 2 : ℝ)) : ℂ)‖ < G.ε
      rw [hnorm]; linarith [min_le_right δ G.ε]
  · intro t v hO hpt
    exact (H t v ⟨hpt.1, hO.1, hpt.2.2.1, hO.2⟩).2

end S3
