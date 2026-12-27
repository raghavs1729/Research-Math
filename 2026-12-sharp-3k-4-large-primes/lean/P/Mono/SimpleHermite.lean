import P.Mono.SimpleChain

/-!
# Mono/SimpleHermite — the Hermite basis at `t₀` on two consecutive digits

`e₀ = t₀^{−n} T^n ((n+1) − (n/t₀) T)`, `e₁ = t₀^{−n} T^n (T − t₀)`: `e₀(t₀) = 1`, `e₀'(t₀) = 0`,
`e₁(t₀) = 0`, `e₁'(t₀) = 1`; both are supported on the digits `n, n + 1`.
-/

open Polynomial

noncomputable section

namespace Circle.Mono

variable (t₀ : ℂ) (n : ℕ)

/-- `e₀` -/
def herm0 : ℂ[X] := C (t₀ ^ n)⁻¹ * X ^ n * (C ((n : ℂ) + 1) - C ((n : ℂ) / t₀) * X)

/-- `e₁` -/
def herm1 : ℂ[X] := C (t₀ ^ n)⁻¹ * X ^ n * (X - C t₀)

variable {t₀}

theorem herm0_eval (ht : t₀ ≠ 0) : (herm0 t₀ n).eval t₀ = 1 := by
  simp only [herm0, eval_mul, eval_C, eval_pow, eval_X, eval_sub]
  field_simp
  ring

theorem herm1_eval : (herm1 t₀ n).eval t₀ = 0 := by
  simp [herm1]

theorem herm0_deriv_eval (ht : t₀ ≠ 0) (hn : 1 ≤ n) : (derivative (herm0 t₀ n)).eval t₀ = 0 := by
  simp only [herm0, derivative_mul, derivative_C, derivative_X_pow, derivative_sub, derivative_X,
    zero_mul, zero_add, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, mul_one, eval_zero]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  push_cast
  field_simp
  ring

theorem herm1_deriv_eval (ht : t₀ ≠ 0) : (derivative (herm1 t₀ n)).eval t₀ = 1 := by
  simp only [herm1, derivative_mul, derivative_C, derivative_X_pow, derivative_sub, derivative_X,
    zero_mul, zero_add, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, mul_zero,
    sub_self, eval_one, eval_zero, sub_zero]
  field_simp

theorem herm0_natDegree_le : (herm0 t₀ n).natDegree ≤ n + 1 := by
  unfold herm0
  refine (natDegree_mul_le).trans ?_
  refine Nat.add_le_add ((natDegree_mul_le).trans ?_) ?_
  · simp
  · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)

theorem herm1_natDegree_le : (herm1 t₀ n).natDegree ≤ n + 1 := by
  unfold herm1
  refine (natDegree_mul_le).trans ?_
  refine Nat.add_le_add ((natDegree_mul_le).trans ?_) ?_
  · simp
  · exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))

theorem X_pow_dvd_herm0 : X ^ n ∣ herm0 t₀ n :=
  ⟨C (t₀ ^ n)⁻¹ * (C ((n : ℂ) + 1) - C ((n : ℂ) / t₀) * X), by unfold herm0; ring⟩

theorem X_pow_dvd_herm1 : X ^ n ∣ herm1 t₀ n :=
  ⟨C (t₀ ^ n)⁻¹ * (X - C t₀), by unfold herm1; ring⟩

end Circle.Mono
