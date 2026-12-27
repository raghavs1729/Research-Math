import P.Poly.OneParameterExists

/-!
# M12: the Lie algebra of a closed subgroup is closed under sums

For a closed subgroup `H` of the units of a real Banach algebra, the set
`{X | ∀ t, exp(t X) ∈ H}` is closed under addition (`add_mem_lie`). Proof: with `L` the local
inverse of `exp` at `0`, `Z_m = L(exp(X/m) exp(Y/m))` satisfies `exp(Z_m) ∈ H`, `Z_m → 0` and
`m Z_m → X + Y` (derivative of `s ↦ L(exp(sX) exp(sY))` at `0`), so `exp_smul_mem_of_tendsto'` applies.
-/

open Filter Topology

namespace CirclePlan.Poly

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem exp_local_inverse :
    ∃ L : A → A, HasFDerivAt L (ContinuousLinearMap.id ℝ A) 1 ∧ L 1 = 0 ∧
      ∀ᶠ w in 𝓝 (1 : A), NormedSpace.exp (L w) = w := by
  have hd : HasStrictFDerivAt (NormedSpace.exp : A → A)
      ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 := by
    have := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
    convert this
    ext x
    simp
  have h0 : NormedSpace.exp (0 : A) = 1 := NormedSpace.exp_zero
  refine ⟨hd.localInverse _ _ _, ?_, ?_, ?_⟩
  · have := hd.to_localInverse.hasFDerivAt
    rw [h0] at this
    convert this
    ext x
    rfl
  · have := hd.localInverse_apply_image
    rwa [h0] at this
  · have := hd.eventually_right_inverse
    rwa [h0] at this

/-- **sums**: if `exp(tX)` and `exp(tY)` lie in `H` for all `t`, so does `exp(t(X+Y))` -/
theorem add_mem_lie (H : Set A) (hH : IsClosed H) (hone : (1 : A) ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H)
    (hinv : ∀ u : Aˣ, (u : A) ∈ H → ((u⁻¹ : Aˣ) : A) ∈ H) (X Y : A)
    (hX : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H) (hY : ∀ t : ℝ, NormedSpace.exp (t • Y) ∈ H) (t : ℝ) :
    NormedSpace.exp (t • (X + Y)) ∈ H := by
  have hpow : ∀ x ∈ H, ∀ n : ℕ, x ^ n ∈ H := by
    intro x hx n
    induction n with
    | zero => simpa using hone
    | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx
  by_cases hXY : X + Y = 0
  · rw [hXY, smul_zero, NormedSpace.exp_zero]; exact hone
  obtain ⟨L, hL, hL1, hLexp⟩ := exp_local_inverse (A := A)
  -- `c(s) = exp(sX) exp(sY)`, `c 0 = 1`, `c'(0) = X + Y`
  set c : ℝ → A := fun s => NormedSpace.exp (s • X) * NormedSpace.exp (s • Y)
  have hc0 : c 0 = 1 := by simp [c]
  have hc : HasDerivAt c (X + Y) 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0
    have h3 := h1.mul h2
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h3
    exact h3
  have hL' : HasFDerivAt L (ContinuousLinearMap.id ℝ A) (c 0) := by rw [hc0]; exact hL
  have hLc : HasDerivAt (L ∘ c) (X + Y) 0 := hL'.comp_hasDerivAt 0 hc
  -- `m Z_m → X + Y` along `s_n = 1/(n+1)`
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hs0 : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
  set Z : ℕ → A := fun n => L (c (s n))
  have hW : Tendsto (fun n => (s n)⁻¹ • Z n) atTop (𝓝 (X + Y)) := by
    have := hLc.tendsto_slope_zero.comp hs0
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, zero_add, hc0, hL1, sub_zero, Z]
  have hcs : Tendsto (fun n => c (s n)) atTop (𝓝 1) := by
    have := hc.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp hs0).1
    rwa [hc0] at this
  have hZ0 : Tendsto Z atTop (𝓝 0) := by
    have := hL.continuousAt.tendsto.comp hcs
    rwa [hL1] at this
  have hev : ∀ᶠ n in atTop, NormedSpace.exp (Z n) = c (s n) ∧ (s n)⁻¹ • Z n ≠ 0 :=
    (hcs.eventually hLexp).and (hW.eventually_ne hXY)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  set V : ℕ → A := fun k => Z (k + N)
  have hspos : ∀ n, 0 < s n := fun n => by simp only [s]; positivity
  have hVne : ∀ k, V k ≠ 0 := fun k h => (hN (k + N) (Nat.le_add_left N k)).2 (by
    simp only [V] at h; rw [h, smul_zero])
  have hVH : ∀ k, NormedSpace.exp (V k) ∈ H := fun k => by
    rw [(hN (k + N) (Nat.le_add_left N k)).1]
    exact hmul _ (hX _) _ (hY _)
  have hV0 : Tendsto V atTop (𝓝 0) := hZ0.comp (tendsto_add_atTop_nat N)
  have hWN := hW.comp (tendsto_add_atTop_nat N)
  have hdir : Tendsto (fun k => ‖V k‖⁻¹ • V k) atTop (𝓝 (‖X + Y‖⁻¹ • (X + Y))) := by
    have h1 := (hWN.norm.inv₀ (norm_ne_zero_iff.mpr hXY)).smul hWN
    refine h1.congr fun k => ?_
    simp only [Function.comp_apply, V]
    have hp := hspos (k + N)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), smul_smul, mul_inv, inv_inv]
    congr 1
    field_simp
  have := exp_smul_mem_of_tendsto' H hH hpow hinv V hV0 hVne hVH _ hdir (t * ‖X + Y‖)
  rwa [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hXY), mul_one] at this

end CirclePlan.Poly
