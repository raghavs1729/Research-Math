import P.S5.MarkedHyp

/-!
# S5/UpperA — the kernel identity at `z = 1` (graphroots.md l.211–214)

`τ_1 = u_1 ∧ u_2 ∧ u_3`, so `ω(1, x) y = 0` says that the triples of list sums of `x` and `y` are
proportional (their cross product vanishes).
-/

open Polynomial Matrix

noncomputable section

namespace Circle.S5c

open Circle

variable {m₁ m₂ m₃ : ℕ}

theorem listSum_zero' (x : Idx m₁ m₂ m₃ → ℂ) : listSum 0 x = ∑ i, x (Sum.inl i) := by
  show ∑ v ∈ Finset.univ.filter (fun v => listOf v = _), x v = _
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

theorem listSum_one' (x : Idx m₁ m₂ m₃ → ℂ) : listSum 1 x = ∑ j, x (Sum.inr (Sum.inl j)) := by
  show ∑ v ∈ Finset.univ.filter (fun v => listOf v = _), x v = _
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

theorem listSum_two' (x : Idx m₁ m₂ m₃ → ℂ) : listSum 2 x = ∑ k, x (Sum.inr (Sum.inr k)) := by
  show ∑ v ∈ Finset.univ.filter (fun v => listOf v = _), x v = _
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

theorem tauZ_one (T : Trio m₁ m₂ m₃) : T.tauZ (1 : ℂ) = altExtend fun _ _ _ => 1 := by
  simp [Trio.tauZ]

theorem omega_one_inl (T : Trio m₁ m₂ m₃) (x y : Idx m₁ m₂ m₃ → ℂ) (i : Fin m₁) :
    (omegaAt T 1 x *ᵥ y) (Sum.inl i) = listSum 2 x * listSum 1 y - listSum 1 x * listSum 2 y := by
  simp only [omegaAt, tauZ_one, mulVec, dotProduct, contract, Fintype.sum_sum_type, altExtend,
    listSum_one', listSum_two', Finset.sum_mul, Finset.mul_sum]
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_one, mul_neg]
  simp only [Finset.sum_neg_distrib, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  ring

theorem omega_one_inr_inl (T : Trio m₁ m₂ m₃) (x y : Idx m₁ m₂ m₃ → ℂ) (j : Fin m₂) :
    (omegaAt T 1 x *ᵥ y) (Sum.inr (Sum.inl j)) =
      listSum 0 x * listSum 2 y - listSum 2 x * listSum 0 y := by
  simp only [omegaAt, tauZ_one, mulVec, dotProduct, contract, Fintype.sum_sum_type, altExtend,
    listSum_zero', listSum_two', Finset.sum_mul, Finset.mul_sum]
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_one, mul_neg]
  simp only [Finset.sum_neg_distrib, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  ring

theorem omega_one_inr_inr (T : Trio m₁ m₂ m₃) (x y : Idx m₁ m₂ m₃ → ℂ) (k : Fin m₃) :
    (omegaAt T 1 x *ᵥ y) (Sum.inr (Sum.inr k)) =
      listSum 1 x * listSum 0 y - listSum 0 x * listSum 1 y := by
  simp only [omegaAt, tauZ_one, mulVec, dotProduct, contract, Fintype.sum_sum_type, altExtend,
    listSum_zero', listSum_one', Finset.sum_mul, Finset.mul_sum]
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_one, mul_neg]
  simp only [Finset.sum_neg_distrib, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  ring

/-- **the kernel identity at a grid point**: if `ω(1,x) y = 0`, `x` has a nonzero list sum on list `i`
and `y` a zero one, then all list sums of `y` vanish (each list nonempty) -/
theorem listSums_zero_of_kernel (T : Trio m₁ m₂ m₃) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (x y : Idx m₁ m₂ m₃ → ℂ) (hk : omegaAt T 1 x *ᵥ y = 0) (i : Fin 3) (hx : listSum i x ≠ 0)
    (hy : listSum i y = 0) : ∀ j, listSum j y = 0 := by
  have e0 := omega_one_inl T x y ⟨0, h₁⟩
  have e1 := omega_one_inr_inl T x y ⟨0, h₂⟩
  have e2 := omega_one_inr_inr T x y ⟨0, h₃⟩
  rw [hk] at e0 e1 e2
  simp only [Pi.zero_apply] at e0 e1 e2
  intro j
  have key : listSum i x * listSum j y = 0 := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hx hy ⊢ <;>
      simp only [hy, mul_zero, zero_mul, sub_zero, zero_sub] at e0 e1 e2 <;>
      first
      | (rw [hy, mul_zero])
      | linear_combination e0 | linear_combination -e0 | linear_combination e1
      | linear_combination -e1 | linear_combination e2 | linear_combination -e2
  exact (mul_eq_zero.mp key).resolve_left hx

end Circle.S5c
