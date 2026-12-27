import P.Poly.OneParameter

/-!
# M12: a closed subgroup in which `1` is not isolated contains a one-parameter subgroup

The closed subgroup theorem input used at quarter/unitary.md l.104–106 ("an infinite compact subgroup has
positive-dimensional identity component"): in a finite-dimensional real Banach algebra, a closed set `H`
stable under powers and inverses of units, containing a sequence `g_n → 1` with `g_n ≠ 1`, contains
`exp(t X)` for all real `t`, for some `X ≠ 0` (`exists_oneParameter`). The local logarithm is the local
inverse of `exp` at `0` (inverse function theorem, derivative `id`), and `X` is a limit point of
`Y_n / ‖Y_n‖` on the compact unit sphere.
-/

open Filter Topology

namespace CirclePlan.Poly

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

theorem exists_oneParameter (H : Set A) (hH : IsClosed H)
    (hpow : ∀ x ∈ H, ∀ n : ℕ, x ^ n ∈ H) (hinv : ∀ u : Aˣ, (u : A) ∈ H → ((u⁻¹ : Aˣ) : A) ∈ H)
    (g : ℕ → A) (hgH : ∀ n, g n ∈ H) (hg1 : Tendsto g atTop (𝓝 1)) (hgne : ∀ n, g n ≠ 1) :
    ∃ X : A, X ≠ 0 ∧ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H := by
  have hd : HasStrictFDerivAt (NormedSpace.exp : A → A)
      ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 := by
    have := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
    convert this
    ext x
    simp
  set Φ := hd.toOpenPartialHomeomorph NormedSpace.exp
  have hcoe : ∀ x, Φ x = NormedSpace.exp x := fun x => by
    simp [Φ, HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  have hsrc : (0 : A) ∈ Φ.source := hd.mem_toOpenPartialHomeomorph_source
  have h0 : Φ 0 = 1 := by rw [hcoe, NormedSpace.exp_zero]
  have h1 : (1 : A) ∈ Φ.target := h0 ▸ Φ.map_source hsrc
  have hsymm1 : Φ.symm 1 = 0 := by rw [← h0, Φ.left_inv hsrc]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg1 (Φ.open_target.mem_nhds h1))
  set Y : ℕ → A := fun n => Φ.symm (g (n + N))
  have hY0 : Tendsto Y atTop (𝓝 0) := by
    have := (Φ.continuousAt_symm h1).tendsto.comp (hg1.comp (tendsto_add_atTop_nat N))
    rwa [hsymm1] at this
  have hexpY : ∀ n, NormedSpace.exp (Y n) = g (n + N) := fun n => by
    rw [← hcoe]; exact Φ.right_inv (hN _ (Nat.le_add_left N n))
  have hYne : ∀ n, Y n ≠ 0 := fun n h => by
    have := hexpY n
    rw [h, NormedSpace.exp_zero] at this
    exact hgne _ this.symm
  have hZ : ∀ n, ‖Y n‖⁻¹ • Y n ∈ Metric.sphere (0 : A) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hYne n))]
  have : ProperSpace A := FiniteDimensional.proper_real A
  obtain ⟨X, hXs, φ, hφ, hlim⟩ := (isCompact_sphere (0 : A) 1).tendsto_subseq hZ
  refine ⟨X, fun h => by simp [h] at hXs, fun t => ?_⟩
  exact exp_smul_mem_of_tendsto' H hH hpow hinv (Y ∘ φ) (hY0.comp hφ.tendsto_atTop)
    (fun n => hYne _) (fun n => by simp only [Function.comp_apply]; rw [hexpY]; exact hgH _) X
    hlim t

end CirclePlan.Poly
