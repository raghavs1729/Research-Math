import P.Poly.LieClosure

/-!
# QA/LieLocal — the local form of the closed subgroup theorem ((M2) of w3-mono.tex l.24–27)

**Statement** (`exists_log_mem`). Let `H` be a closed subgroup of the units of a finite-dimensional real Banach
algebra and `𝔥 = {X | ∀ t, exp(t X) ∈ H}`. If `g_n ∈ H` and `g_n → 1`, then some `g_n` is `exp X` with `X ∈ 𝔥`
(apply it to tails: all but finitely many are).

Proof (Hall, Theorem 3.23). Let `P` be a projection onto `𝔥`. `F(Z) = exp(P Z) exp(Z − P Z)` has derivative `1` at
`0`, so `g_n = exp(X_n) exp(Y_n)` with `X_n ∈ 𝔥`, `P Y_n = 0`, `Y_n → 0`. If `Y_n ≠ 0` for all `n`, then
`exp(Y_n) ∈ H`, and a limit `Y` of `Y_n / ‖Y_n‖` lies in `𝔥` and in `ker P`, although `‖Y‖ = 1`.
-/

open Filter Topology CirclePlan.Poly

namespace QA

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

theorem exists_log_mem (H : Set A) (hH : IsClosed H) (hone : (1 : A) ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) (hinv : ∀ u : Aˣ, (u : A) ∈ H → ((u⁻¹ : Aˣ) : A) ∈ H)
    (𝔥 : Submodule ℝ A) (h𝔥 : ∀ X, X ∈ 𝔥 ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H)
    (g : ℕ → A) (hgH : ∀ n, g n ∈ H) (hg1 : Tendsto g atTop (𝓝 1)) :
    ∃ n, ∃ X ∈ 𝔥, NormedSpace.exp X = g n := by
  have hpow : ∀ x ∈ H, ∀ n : ℕ, x ^ n ∈ H := by
    intro x hx n
    induction n with
    | zero => simpa using hone
    | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx
  have hexp1 : ∀ X ∈ 𝔥, NormedSpace.exp X ∈ H := fun X hX => by
    simpa using (h𝔥 X).mp hX 1
  -- a projection onto `𝔥`
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective 𝔥.subtype (Submodule.ker_subtype _)
  set P : A →L[ℝ] A := LinearMap.toContinuousLinearMap (𝔥.subtype ∘ₗ L)
  have hP𝔥 : ∀ Z, P Z ∈ 𝔥 := fun Z => (L Z).2
  have hPid : ∀ X ∈ 𝔥, P X = X := fun X hX => by
    have := congrArg (fun f => f ⟨X, hX⟩) hL
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    show ((L X : 𝔥) : A) = X
    exact congrArg Subtype.val this
  set F : A → A := fun Z => NormedSpace.exp (P Z) * NormedSpace.exp (Z - P Z)
  have hF0 : F 0 = 1 := by simp [F, NormedSpace.exp_zero]
  have hd : HasStrictFDerivAt F ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 := by
    have hexp := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
    have h1 : HasStrictFDerivAt (fun Z => NormedSpace.exp (P Z)) ((1 : A →L[ℝ] A).comp P) 0 :=
      HasStrictFDerivAt.comp (0 : A) (by rw [map_zero]; exact hexp) P.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun Z => NormedSpace.exp (Z - P Z))
        ((1 : A →L[ℝ] A).comp (ContinuousLinearMap.id ℝ A - P)) 0 :=
      HasStrictFDerivAt.comp (0 : A) (f := fun Z => Z - P Z) (by rw [map_zero, sub_zero]; exact hexp)
        ((hasStrictFDerivAt_id 0).sub P.hasStrictFDerivAt)
    have h3 := h1.mul' h2
    convert h3 using 1
    ext Z
    simp [NormedSpace.exp_zero]
  have hG0 : hd.localInverse _ _ _ 1 = 0 := by
    have := hd.localInverse_apply_image; rwa [hF0] at this
  have hGr : ∀ᶠ w in 𝓝 (1 : A), F (hd.localInverse _ _ _ w) = w := by
    have := hd.eventually_right_inverse; rwa [hF0] at this
  have hGc : Tendsto (hd.localInverse _ _ _) (𝓝 (1 : A)) (𝓝 0) := by
    have := hd.to_localInverse.continuousAt.tendsto
    rwa [hF0, hG0] at this
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg1.eventually hGr)
  set Z : ℕ → A := fun n => hd.localInverse _ _ _ (g (n + N))
  have hZ0 : Tendsto Z atTop (𝓝 0) := hGc.comp (hg1.comp (tendsto_add_atTop_nat N))
  have hFZ : ∀ n, F (Z n) = g (n + N) := fun n => hN _ (Nat.le_add_left N n)
  by_contra hcon
  push Not at hcon
  set Y : ℕ → A := fun n => Z n - P (Z n)
  have hYne : ∀ n, Y n ≠ 0 := fun n h => by
    refine hcon (n + N) (P (Z n)) (hP𝔥 _) ?_
    have h1 := hFZ n
    simp only [F] at h1
    rw [show Z n - P (Z n) = 0 from h, NormedSpace.exp_zero, mul_one] at h1
    exact h1
  have hY0 : Tendsto Y atTop (𝓝 0) := by
    have := hZ0.sub ((P.continuous.tendsto 0).comp hZ0)
    simpa using this
  have hYH : ∀ n, NormedSpace.exp (Y n) ∈ H := by
    intro n
    have h1 : NormedSpace.exp (Y n) = ((expUnit (P (Z n)))⁻¹ : Aˣ) * g (n + N) := by
      rw [← hFZ n]
      show _ = _ * (((expUnit (P (Z n)) : Aˣ) : A) * NormedSpace.exp (Y n))
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [h1]
    exact hmul _ (hinv _ (hexp1 _ (hP𝔥 _))) _ (hgH _)
  have hPY : ∀ n, P (Y n) = 0 := fun n => by
    simp only [Y, map_sub, hPid _ (hP𝔥 _), sub_self]
  have hsph : ∀ n, ‖Y n‖⁻¹ • Y n ∈ Metric.sphere (0 : A) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hYne n))]
  have : ProperSpace A := FiniteDimensional.proper_real A
  obtain ⟨X, hXs, φ, hφ, hlim⟩ := (isCompact_sphere (0 : A) 1).tendsto_subseq hsph
  have hX𝔥 : X ∈ 𝔥 := (h𝔥 X).mpr fun t =>
    exp_smul_mem_of_tendsto' H hH hpow hinv (Y ∘ φ) (hY0.comp hφ.tendsto_atTop) (fun n => hYne _)
      (fun n => hYH _) X hlim t
  have hPX : P X = 0 := by
    have h1 := (P.continuous.tendsto X).comp hlim
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
    simp only [Function.comp_apply, map_smul, hPY, smul_zero]
  rw [hPid X hX𝔥] at hPX
  simp [hPX] at hXs

end QA
