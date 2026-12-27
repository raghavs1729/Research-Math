import P.Claim4.Statement

/-!
# Alternation of the three-arrays, and `J` on zero-sum vectors

* `c4_altExtend_swap12`, `c4_altExtend_swap23`: `altExtend g` is alternating;
* `tri_altExtend_self₁₂`, `tri_altExtend_self₂₃`: hence `the trio (altExtend g)` is an alternating trilinear map;
* `tri_Jform_zeroSum`: `J(p, e, k) = 0` when `e` is zero-sum (`J = u_A ∧ u_B ∧ u_C`).
-/

open Matrix

noncomputable section

namespace Circle

variable {F : Type*} [Field F] {m₁ m₂ m₃ : ℕ}

theorem c4_altExtend_swap12 (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (a b c : Idx m₁ m₂ m₃) :
    altExtend g b a c = -altExtend g a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;> simp [altExtend]

theorem c4_altExtend_swap23 (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (a b c : Idx m₁ m₂ m₃) :
    altExtend g a c b = -altExtend g a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;> simp [altExtend]

theorem tri_apply' (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F) (ξ u v : Idx m₁ m₂ m₃ → F) :
    tri τ ξ u v = ∑ a, ∑ b, ∑ c, ξ c * u a * v b * τ c a b := by
  rw [tri_apply]
  simp only [dotProduct, mulVec, contract, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- a sum of `f a b` antisymmetric in `(a, b)`, against `u a u b`, vanishes -/
theorem sum_antisymm_eq_zero [CharZero F] {ι : Type*} [Fintype ι] (u : ι → F) (f : ι → ι → F)
    (hf : ∀ a b, f b a = -f a b) : ∑ a, ∑ b, u a * u b * f a b = 0 := by
  have h : ∑ a, ∑ b, u a * u b * f a b = -∑ a, ∑ b, u a * u b * f a b := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hf]; ring
  have h2 : (2 : F) * ∑ a, ∑ b, u a * u b * f a b = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

variable [CharZero F]

theorem tri_altExtend_self₂₃ (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (ξ u : Idx m₁ m₂ m₃ → F) :
    tri (altExtend g) ξ u u = 0 := by
  rw [tri_apply']
  have : ∀ a b, ∑ c, ξ c * u a * u b * altExtend g c a b = u a * u b * ∑ c, ξ c * altExtend g c a b := by
    intro a b; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  simp_rw [this]
  refine sum_antisymm_eq_zero u _ fun a b => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by rw [c4_altExtend_swap23]; ring

theorem tri_altExtend_self₁₂ (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (u v : Idx m₁ m₂ m₃ → F) :
    tri (altExtend g) u u v = 0 := by
  rw [tri_apply']
  have : ∀ a, ∑ b, ∑ c, u c * u a * v b * altExtend g c a b =
      ∑ c, u a * u c * ∑ b, v b * altExtend g c a b := by
    intro a; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [this]
  refine sum_antisymm_eq_zero u _ fun a c => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [c4_altExtend_swap12]; ring

theorem tri_altExtend_swap12 (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (u v w : Idx m₁ m₂ m₃ → F) :
    tri (altExtend g) v u w = -tri (altExtend g) u v w := by
  have := tri_altExtend_self₁₂ g (u + v) w
  simp only [map_add, LinearMap.add_apply, tri_altExtend_self₁₂, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

theorem tri_altExtend_swap23 (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (u v w : Idx m₁ m₂ m₃ → F) :
    tri (altExtend g) u w v = -tri (altExtend g) u v w := by
  have := tri_altExtend_self₂₃ g u (v + w)
  simp only [map_add, LinearMap.add_apply, tri_altExtend_self₂₃, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

omit [CharZero F] in
theorem listSum_apply (l : Fin 3) (x : Idx m₁ m₂ m₃ → F) :
    listSum l x = ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), x v := rfl

omit [CharZero F] in
theorem listSum_zero (x : Idx m₁ m₂ m₃ → F) : listSum 0 x = ∑ i, x (Sum.inl i) := by
  rw [listSum_apply, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

omit [CharZero F] in
theorem listSum_one (x : Idx m₁ m₂ m₃ → F) : listSum 1 x = ∑ i, x (Sum.inr (Sum.inl i)) := by
  rw [listSum_apply, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

omit [CharZero F] in
theorem listSum_two (x : Idx m₁ m₂ m₃ → F) : listSum 2 x = ∑ i, x (Sum.inr (Sum.inr i)) := by
  rw [listSum_apply, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

omit [CharZero F] in
theorem listSum_eq_zero_of_mem {x : Idx m₁ m₂ m₃ → F} (hx : x ∈ (zeroSum : Submodule F _)) (l : Fin 3) :
    listSum l x = 0 := by
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at hx
  exact hx l

omit [CharZero F] in
/-- `ι_e J = 0` for zero-sum `e` -/
theorem contract_Jform_zeroSum {e : Idx m₁ m₂ m₃ → F} (he : e ∈ (zeroSum : Submodule F _)) :
    contract (Jform (F := F)) e = 0 := by
  have h0 := listSum_eq_zero_of_mem he 0
  have h1 := listSum_eq_zero_of_mem he 1
  have h2 := listSum_eq_zero_of_mem he 2
  rw [listSum_zero] at h0; rw [listSum_one] at h1; rw [listSum_two] at h2
  ext a b
  simp only [contract, Matrix.zero_apply, Fintype.sum_sum_type]
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [Jform, altExtend, Finset.sum_neg_distrib, h0, h1, h2]

/-- `J(p, e, k) = 0` for zero-sum `e` -/
theorem tri_Jform_zeroSum (p : Idx m₁ m₂ m₃ → F) {e : Idx m₁ m₂ m₃ → F}
    (he : e ∈ (zeroSum : Submodule F _)) (k : Idx m₁ m₂ m₃ → F) : tri (Jform (F := F)) p e k = 0 := by
  rw [Jform, tri_altExtend_swap12, ← Jform, tri_apply, contract_Jform_zeroSum he]
  simp

end Circle
