import P.Poly.LieClosure

/-!
# M12: the Lie algebra of a closed subgroup is a Lie subalgebra

For `H` a closed subgroup of the units of a real Banach algebra `A`, let `𝔥 = {X | ∀ t, exp(t X) ∈ H}`.
Then `𝔥` is a closed real subspace (`lie_smul_mem`, `add_mem_lie`, `isClosed_lie`), invariant under
conjugation by `H` (`lie_conj_mem`), and closed under the commutator (`lie_bracket_mem`): `[X, Y]` is the
derivative at `0` of `s ↦ exp(sX) Y exp(−sX) ∈ 𝔥`. This is the Lie-algebra input of quarter/unitary.md
l.104–118 ("A proper nonzero Lie subalgebra of `so₃` …", "The Lie algebra therefore gives all `su₂` …").
-/

open Filter Topology

namespace CirclePlan.Poly

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- conjugation by a unit, as a ring homomorphism -/
def conjRingHom (u : Aˣ) : A →+* A where
  toFun x := u * x * ↑u⁻¹
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]

theorem exp_conj (u : Aˣ) (x : A) :
    NormedSpace.exp (u * x * ↑u⁻¹) = u * NormedSpace.exp x * ↑u⁻¹ := by
  have hc : Continuous (conjRingHom u) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (conjRingHom u) hc x (mem_ball_expSeries x)
  exact this.symm

variable (H : Set A) (hH : IsClosed H) (hone : (1 : A) ∈ H) (hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H)
  (hinv : ∀ u : Aˣ, (u : A) ∈ H → ((u⁻¹ : Aˣ) : A) ∈ H)

omit [CompleteSpace A] in
theorem lie_smul_mem (X : A) (hX : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H) (r : ℝ) (t : ℝ) :
    NormedSpace.exp (t • (r • X)) ∈ H := by
  rw [smul_smul]; exact hX _

include hH in
theorem isClosed_lie : IsClosed {X : A | ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H} := by
  have : {X : A | ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H} =
      ⋂ t : ℝ, (fun X : A => NormedSpace.exp (t • X)) ⁻¹' H := by
    ext X; simp
  rw [this]
  exact isClosed_iInter fun t => hH.preimage (exp_continuous_real.comp (continuous_const_smul t))

include hmul in
theorem lie_conj_mem (X : A) (hX : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H) (u : Aˣ)
    (hu : (u : A) ∈ H) (hu' : ((u⁻¹ : Aˣ) : A) ∈ H) (t : ℝ) :
    NormedSpace.exp (t • ((u : A) * X * ↑u⁻¹)) ∈ H := by
  rw [show t • ((u : A) * X * ↑u⁻¹) = (u : A) * (t • X) * ↑u⁻¹ by
    rw [mul_smul_comm, smul_mul_assoc], exp_conj]
  exact hmul _ (hmul _ hu _ (hX t)) _ hu'

include hH hone hmul hinv in
/-- **brackets**: `𝔥` is closed under the commutator -/
theorem lie_bracket_mem (X Y : A) (hX : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H)
    (hY : ∀ t : ℝ, NormedSpace.exp (t • Y) ∈ H) (t : ℝ) :
    NormedSpace.exp (t • (X * Y - Y * X)) ∈ H := by
  set 𝔥 := {X : A | ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H}
  have hcl : IsClosed 𝔥 := isClosed_lie H hH
  have hadd : ∀ a ∈ 𝔥, ∀ b ∈ 𝔥, a + b ∈ 𝔥 := fun a ha b hb =>
    add_mem_lie H hH hone hmul hinv a b ha hb
  have hsmul : ∀ a ∈ 𝔥, ∀ r : ℝ, r • a ∈ 𝔥 := fun a ha r => lie_smul_mem H a ha r
  -- `f(s) = exp(sX) Y exp(−sX)`
  set f : ℝ → A := fun s => NormedSpace.exp (s • X) * Y * NormedSpace.exp (s • -X)
  have hf : HasDerivAt f (X * Y - Y * X) 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) 0
    have h3 := (h1.mul_const Y).mul h2
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h3
    convert h3 using 1
    noncomm_ring
  have hfmem : ∀ s, f s ∈ 𝔥 := fun s => by
    have hinv' : (((expUnit (s • X))⁻¹ : Aˣ) : A) = NormedSpace.exp (s • -X) := by
      show NormedSpace.exp (-(s • X)) = _
      rw [smul_neg]
    have := lie_conj_mem H hmul Y hY (expUnit (s • X)) (hX s)
      (by rw [hinv', smul_neg, ← neg_smul]; exact hX (-s))
    have hfs : f s = ((expUnit (s • X) : Aˣ) : A) * Y * (((expUnit (s • X))⁻¹ : Aˣ) : A) := by
      rw [hinv']; rfl
    rw [hfs]; exact this
  have hf0 : f 0 = Y := by simp [f]
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hs0 : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
  have hlim := hf.tendsto_slope_zero.comp hs0
  have hmem : ∀ n, ((fun r : ℝ => r⁻¹ • (f (0 + r) - f 0)) ∘ s) n ∈ 𝔥 := fun n => by
    simp only [Function.comp_apply, zero_add, hf0, sub_eq_add_neg]
    rw [← neg_one_smul ℝ Y]
    exact hsmul _ (hadd _ (hfmem _) _ (hsmul _ hY _)) _
  exact hcl.mem_of_tendsto hlim (Eventually.of_forall hmem) t

end CirclePlan.Poly
