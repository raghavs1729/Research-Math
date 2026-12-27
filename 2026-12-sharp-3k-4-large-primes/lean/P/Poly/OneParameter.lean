import Mathlib

/-!
# M12: the key step of the closed subgroup theorem (one-parameter subgroups)

quarter/unitary.md l.104–106 uses the closed subgroup theorem ("an infinite compact subgroup has
positive-dimensional identity component"), absent from mathlib. Its key step, proved here without a matrix
logarithm, in any complete normed `ℝ`-algebra: if `H` is a closed set stable under powers, `exp(Y_n) ∈ H`,
`Y_n → 0`, `Y_n ≠ 0` and `Y_n / ‖Y_n‖ → X`, then `exp(t X) ∈ H` for every `t ≥ 0`
(`exp_smul_mem_of_tendsto`). Proof: `m_n = ⌊t/‖Y_n‖⌋`, `exp(Y_n)^{m_n} = exp(m_n Y_n) → exp(t X)`.
-/

open Filter Topology

namespace CirclePlan.Poly

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem mem_ball_expSeries (x : A) :
    x ∈ Metric.eball (0 : A) (NormedSpace.expSeries ℝ A).radius :=
  (NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _

/-- continuity of `exp` for a real Banach algebra (mathlib states it for `ℚ`-normed algebras) -/
theorem exp_continuous_real : Continuous (NormedSpace.exp : A → A) := by
  rw [← continuousOn_univ, ← Metric.eball_top_eq_univ (0 : A),
    ← NormedSpace.expSeries_radius_eq_top ℝ A]
  exact NormedSpace.continuousOn_exp

theorem exp_add_of_commute_real {x y : A} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h (mem_ball_expSeries x) (mem_ball_expSeries y)

theorem exp_nsmul_real (n : ℕ) (x : A) : NormedSpace.exp (n • x) = NormedSpace.exp x ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, NormedSpace.exp_zero]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, exp_add_of_commute_real ((Commute.refl x).smul_left n), ih]

/-- `exp x` as a unit, with inverse `exp (−x)` -/
noncomputable def expUnit (x : A) : Aˣ where
  val := NormedSpace.exp x
  inv := NormedSpace.exp (-x)
  val_inv := by
    rw [← exp_add_of_commute_real (Commute.refl x).neg_right, add_neg_cancel, NormedSpace.exp_zero]
  inv_val := by
    rw [← exp_add_of_commute_real (Commute.refl x).neg_left, neg_add_cancel, NormedSpace.exp_zero]

theorem exp_smul_mem_of_tendsto (H : Set A) (hH : IsClosed H)
    (hpow : ∀ x ∈ H, ∀ n : ℕ, x ^ n ∈ H) (Y : ℕ → A) (hY0 : Tendsto Y atTop (𝓝 0))
    (hYne : ∀ n, Y n ≠ 0) (hYH : ∀ n, NormedSpace.exp (Y n) ∈ H) (X : A)
    (hX : Tendsto (fun n => ‖Y n‖⁻¹ • Y n) atTop (𝓝 X)) (t : ℝ) (ht : 0 ≤ t) :
    NormedSpace.exp (t • X) ∈ H := by
  set m : ℕ → ℕ := fun n => ⌊t / ‖Y n‖⌋₊
  have hpos : ∀ n, 0 < ‖Y n‖ := fun n => norm_pos_iff.mpr (hYne n)
  have hnorm0 : Tendsto (fun n => ‖Y n‖) atTop (𝓝 0) := by
    exact tendsto_norm_zero.comp hY0
  -- `m_n ‖Y_n‖ → t`
  have hmt : Tendsto (fun n => (m n : ℝ) * ‖Y n‖) atTop (𝓝 t) := by
    have hup : ∀ n, (m n : ℝ) * ‖Y n‖ ≤ t := fun n => by
      have := Nat.floor_le (div_nonneg ht (hpos n).le)
      calc (m n : ℝ) * ‖Y n‖ ≤ t / ‖Y n‖ * ‖Y n‖ := by gcongr
        _ = t := div_mul_cancel₀ t (hpos n).ne'
    have hlow : ∀ n, t - ‖Y n‖ ≤ (m n : ℝ) * ‖Y n‖ := fun n => by
      have := Nat.lt_floor_add_one (t / ‖Y n‖)
      have h2 : t / ‖Y n‖ * ‖Y n‖ = t := div_mul_cancel₀ t (hpos n).ne'
      have h3 : t / ‖Y n‖ * ‖Y n‖ < ((m n : ℝ) + 1) * ‖Y n‖ :=
        mul_lt_mul_of_pos_right this (hpos n)
      nlinarith
    have hl : Tendsto (fun n => t - ‖Y n‖) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub hnorm0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow hup
  -- `m_n Y_n → t X`
  have hmY : Tendsto (fun n => ((m n : ℝ) * ‖Y n‖) • (‖Y n‖⁻¹ • Y n)) atTop (𝓝 (t • X)) :=
    hmt.smul hX
  have heq : ∀ n, ((m n : ℝ) * ‖Y n‖) • (‖Y n‖⁻¹ • Y n) = m n • Y n := fun n => by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos n).ne', mul_one, Nat.cast_smul_eq_nsmul]
  simp only [heq] at hmY
  have hexp := (exp_continuous_real.tendsto (t • X)).comp hmY
  refine hH.mem_of_tendsto hexp (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  rw [exp_nsmul_real]
  exact hpow _ (hYH n) _

/-- the two-sided version: if `H` is also stable under inverses of units, `exp(t X) ∈ H` for all
real `t` (the one-parameter subgroup `t ↦ exp(t X)` lies in `H`) -/
theorem exp_smul_mem_of_tendsto' (H : Set A) (hH : IsClosed H)
    (hpow : ∀ x ∈ H, ∀ n : ℕ, x ^ n ∈ H) (hinv : ∀ u : Aˣ, (u : A) ∈ H → ((u⁻¹ : Aˣ) : A) ∈ H)
    (Y : ℕ → A) (hY0 : Tendsto Y atTop (𝓝 0))
    (hYne : ∀ n, Y n ≠ 0) (hYH : ∀ n, NormedSpace.exp (Y n) ∈ H) (X : A)
    (hX : Tendsto (fun n => ‖Y n‖⁻¹ • Y n) atTop (𝓝 X)) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ H := by
  rcases le_total 0 t with ht | ht
  · exact exp_smul_mem_of_tendsto H hH hpow Y hY0 hYne hYH X hX t ht
  have hs := exp_smul_mem_of_tendsto H hH hpow Y hY0 hYne hYH X hX (-t) (by linarith)
  have hinv' : ((expUnit ((-t) • X))⁻¹ : Aˣ) = NormedSpace.exp (t • X) := by
    show NormedSpace.exp (-((-t) • X)) = _
    rw [neg_smul, neg_neg]
  rw [← hinv']
  exact hinv _ hs

end CirclePlan.Poly
