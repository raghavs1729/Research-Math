import P.S45.Pt2Graph

/-!
# S45/Pt3Sep — under separation, the conormal `ν_i(t, v)` depends only on the list-`i` part of `v`

`nu_sep`: if `p_l(t, v)` depends only on the list-`l` coordinates of `v ∈ E`, then at two chart points
`(t, v)`, `(t, v')` with the same list-`i` coordinates, `ν_i(t, v) = ν_i(t, v')`.
-/

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- `π_i z` is zero-sum -/
theorem projL_mem_zeroSum (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1) (i : Fin 3)
    (z : Idx m₁ m₂ m₃ → ℂ) : FocalChart.projL i z ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  rw [zeroSum, Submodule.mem_iInf]
  intro l
  rw [LinearMap.mem_ker, G16.listSum_def]
  by_cases hl : l = i
  · subst hl
    have h1 : ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), FocalChart.projL l z b =
        ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), (z b - eVec l b * listSum l z) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_filter] at hb
      simp [FocalChart.projL, hb.2]
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← G16.listSum_def l (eVec l), hε, ← G16.listSum_def]
    ring
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_filter] at hb
    have : listOf b ≠ i := fun h => hl (hb.2.symm.trans h)
    simp [FocalChart.projL, this]

/-- under the separation hypothesis the conormal `ν_i(t, v)` depends only on the list-`i` part of `v` -/
theorem nu_sep {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1)
    (t : ℂ) (v v' : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) (hP : G.Pt t v) (hP' : G.Pt t v')
    (hvv : ∀ a, listOf a = i → v a = v' a) (z : Idx m₁ m₂ m₃ → ℂ) :
    G.nu t v z i = G.nu t v' z i := by
  obtain ⟨-, ht, hv, hvρ⟩ := hP
  obtain ⟨-, -, hv', hvρ'⟩ := hP'
  obtain ⟨-, -, -, hhol, -⟩ := hG
  set u : Idx m₁ m₂ m₃ → ℂ := FocalChart.projL i z with hu
  have huE : u ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projL_mem_zeroSum hε i z
  set f : (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun w => G.p t w i with hf
  have hdiff : ∀ x, ‖x - G.v₀‖ < G.ρ → DifferentiableAt ℂ f x := by
    intro x hx
    have hmem : (t, x) ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
      ⟨by simpa using ht, by simpa [dist_eq_norm] using hx⟩
    have hopen : IsOpen (Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have h1 := (hhol (t, x) hmem).differentiableAt (hopen.mem_nhds hmem)
    have h2 : DifferentiableAt ℂ (fun w : Idx m₁ m₂ m₃ → ℂ => G.p t w) x :=
      h1.comp x (differentiableAt_const t |>.prodMk differentiableAt_id)
    exact (differentiableAt_apply i _).comp x h2
  have hline : ∀ x : Idx m₁ m₂ m₃ → ℂ, ‖x - G.v₀‖ < G.ρ →
      HasDerivAt (fun s : ℂ => f (x + s • u)) (fderiv ℂ f x u) 0 := by
    intro x hx
    have h1 : HasDerivAt (fun s : ℂ => x + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add x
    have h2 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • u) := by
      rw [zero_smul, add_zero]; exact (hdiff x hx).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℂ) h1
  have heq : (fun s : ℂ => f (v + s • u)) = fun s : ℂ => f (v' + s • u) := by
    funext s
    refine hsep t _ _ i ((zeroSum : Submodule ℂ _).add_mem hv ((zeroSum : Submodule ℂ _).smul_mem s huE))
      ((zeroSum : Submodule ℂ _).add_mem hv' ((zeroSum : Submodule ℂ _).smul_mem s huE)) fun a ha => ?_
    simp only [Pi.add_apply, hvv a ha]
  have hfd : fderiv ℂ f v u = fderiv ℂ f v' u := by
    have h1 := hline v hvρ
    rw [heq] at h1
    exact h1.unique (hline v' hvρ')
  show listSum i z + t * G.dG t v i (FocalChart.projL i z) = listSum i z + t * G.dG t v' i (FocalChart.projL i z)
  have e1 : G.dG t v i (FocalChart.projL i z) = -(fderiv ℂ f v u) := rfl
  have e2 : G.dG t v' i (FocalChart.projL i z) = -(fderiv ℂ f v' u) := rfl
  rw [e1, e2, hfd]

end S45

end Circle
