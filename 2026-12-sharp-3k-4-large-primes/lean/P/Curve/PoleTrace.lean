import Mathlib

open scoped WithZero

namespace CirclePlan.Curve

/-- one dominant embedding: the valuation of the trace is that of the dominant conjugate -/
theorem val_trace_eq {K E Ω : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (u : Valuation Ω Γ) (i : E →ₐ[K] Ω) (x : E)
    (hx : 1 < u (i x)) (hoth : ∀ σ : E →ₐ[K] Ω, σ ≠ i → u (σ x) ≤ 1) :
    u (algebraMap K Ω (Algebra.trace K E x)) = u (i x) := by
  classical
  rw [trace_eq_sum_embeddings Ω, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  apply Valuation.map_add_eq_of_lt_left
  have h1 : u (∑ σ ∈ Finset.univ.erase i, σ x) ≤ 1 :=
    Valuation.map_sum_le u (fun σ hσ => hoth σ (Finset.ne_of_mem_erase hσ))
  exact h1.trans_lt hx

/-- if all conjugates of `a` are integral, the norm is below each conjugate -/
theorem val_norm_le {K E Ω : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (u : Valuation Ω Γ) (i : E →ₐ[K] Ω) (a : E)
    (ha : ∀ σ : E →ₐ[K] Ω, u (σ a) ≤ 1) :
    u (algebraMap K Ω (Algebra.norm K a)) ≤ u (i a) := by
  classical
  rw [Algebra.norm_eq_prod_embeddings K Ω, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    map_mul, map_prod]
  have h1 : ∏ σ ∈ Finset.univ.erase i, u (σ a) ≤ 1 := Finset.prod_le_one (fun σ _ => ha σ)
  calc u (i a) * ∏ σ ∈ Finset.univ.erase i, u (σ a) ≤ u (i a) * 1 := mul_le_mul_right h1 _
    _ = u (i a) := mul_one _

/-- a valuation whose nonzero values are integral powers of `u π < 1` is discrete with uniformizer `π` -/
theorem exists_int_valuation {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (u : Valuation F Γ)
    (π : F) (hπ0 : π ≠ 0) (hπ : u π < 1) (h : ∀ x : F, x ≠ 0 → ∃ m : ℤ, u x = u π ^ m) :
    ∃ v : Valuation F ℤᵐ⁰, Function.Surjective v ∧ v.valuationSubring = u.valuationSubring ∧
      v π = WithZero.exp (-1 : ℤ) := by
  classical
  have hγ0 : 0 < u π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff u).2 hπ0)
  have hanti : StrictAnti (fun m : ℤ => u π ^ m) := zpow_right_strictAnti₀ hγ0 hπ
  let e : F → ℤ := fun x => if hx : x = 0 then 0 else Classical.choose (h x hx)
  have he : ∀ x : F, x ≠ 0 → u x = u π ^ e x := by
    intro x hx
    simp only [e, dite_eq_right hx]
    exact Classical.choose_spec (h x hx)
  have huniq : ∀ (x : F) (n : ℤ), x ≠ 0 → u x = u π ^ n → e x = n := by
    intro x n hx hn
    exact hanti.injective ((he x hx).symm.trans hn)
  have hmul : ∀ x y : F, x ≠ 0 → y ≠ 0 → e (x * y) = e x + e y := by
    intro x y hx hy
    apply huniq _ _ (mul_ne_zero hx hy)
    rw [map_mul, he x hx, he y hy, zpow_add₀ hγ0.ne']
  let v : Valuation F ℤᵐ⁰ :=
    { toFun := fun x => if x = 0 then 0 else WithZero.exp (-(e x))
      map_zero' := by simp
      map_one' := by
        have : e 1 = 0 := huniq 1 0 one_ne_zero (by simp)
        simp [this]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right (mul_ne_zero hx hy), hmul x y hx hy, neg_add,
          WithZero.exp_add]
      map_add_le_max' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        by_cases hxy : x + y = 0
        · simp [hxy]
        simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy]
        rcases le_max_iff.1 (u.map_add x y) with h1 | h1
        · rw [he _ hxy, he x hx] at h1
          exact le_max_of_le_left (WithZero.exp_le_exp.2 (neg_le_neg (hanti.le_iff_ge.1 h1)))
        · rw [he _ hxy, he y hy] at h1
          exact le_max_of_le_right (WithZero.exp_le_exp.2 (neg_le_neg (hanti.le_iff_ge.1 h1))) }
  have hv : ∀ x : F, x ≠ 0 → v x = WithZero.exp (-(e x)) := fun x hx => ite_eq_right hx
  refine ⟨v, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy]; exact map_zero v⟩
    · refine ⟨π ^ (-(WithZero.log y)), ?_⟩
      have hne : π ^ (-(WithZero.log y)) ≠ 0 := zpow_ne_zero _ hπ0
      rw [hv _ hne, huniq _ (-(WithZero.log y)) hne (by rw [map_zpow₀]), neg_neg,
        WithZero.exp_log hy]
  · ext x
    rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff]
    by_cases hx : x = 0
    · simp [hx]
    rw [hv x hx, he x hx, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor
    · intro h1
      have : (0:ℤ) ≤ e x := by linarith
      simpa using hanti.antitone this
    · intro h1
      have : (0:ℤ) ≤ e x := hanti.le_iff_ge.1 (by simpa using h1)
      linarith
  · rw [hv π hπ0, huniq π 1 hπ0 (by simp)]

end CirclePlan.Curve

#print axioms CirclePlan.Curve.val_trace_eq
#print axioms CirclePlan.Curve.val_norm_le
#print axioms CirclePlan.Curve.exists_int_valuation
