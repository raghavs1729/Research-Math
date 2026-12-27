import P.S3.OrdAux

/-!
# S3/PolarI1 — tensor identities for B3.14 (i)

* `altExtend_cases`: an entry of `altExtend g` is `0`, `g i j k` or `−g i j k`, by a pattern not depending on `g`;
* `contract_J_congr`: `ι_p J` depends only on the list sums of `p` (`J = u_A ∧ u_B ∧ u_C`);
  `contract_J_zero`: it vanishes when all list sums vanish;
* `contract_Sexp`: on `E`, `ι_v S_exp = ι_v S_neg + ι_{b·v} J` (`b` = lifted starts).
-/

open MvPolynomial Circle

noncomputable section

namespace S3

namespace PI

variable {m₁ m₂ m₃ : ℕ} {F : Type*} [Field F]

/-- an entry of an alternating extension -/
theorem altExtend_cases (a b c : Idx m₁ m₂ m₃) :
    (∀ g : Fin m₁ → Fin m₂ → Fin m₃ → F, altExtend g a b c = 0) ∨
    (∃ i j k, ∀ g : Fin m₁ → Fin m₂ → Fin m₃ → F, altExtend g a b c = g i j k) ∨
    (∃ i j k, ∀ g : Fin m₁ → Fin m₂ → Fin m₃ → F, altExtend g a b c = -g i j k) := by
  rcases a with i | i | i <;> rcases b with j | j | j <;> rcases c with k | k | k <;>
    first
    | exact Or.inl fun g => rfl
    | exact Or.inr (Or.inl ⟨_, _, _, fun g => rfl⟩)
    | exact Or.inr (Or.inr ⟨_, _, _, fun g => rfl⟩)

/-- `altExtend (g · c) = altExtend g · c`-type linearity, entrywise -/
theorem altExtend_add (g h : Fin m₁ → Fin m₂ → Fin m₃ → F) (a b c : Idx m₁ m₂ m₃) :
    altExtend (fun i j k => g i j k + h i j k) a b c = altExtend g a b c + altExtend h a b c := by
  rcases altExtend_cases (F := F) a b c with h0 | ⟨i, j, k, h1⟩ | ⟨i, j, k, h1⟩
  · rw [h0, h0, h0, add_zero]
  · rw [h1, h1, h1]
  · rw [h1, h1, h1, neg_add]

theorem listSum_apply (l : Fin 3) (p : Idx m₁ m₂ m₃ → F) :
    listSum l p = ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), p v := rfl

/-- **`ι_p J` depends only on the list sums** -/
theorem contract_J_congr (p p' : Idx m₁ m₂ m₃ → F) (h : ∀ l, listSum l p = listSum l p')
    (a b : Idx m₁ m₂ m₃) : contract Jform p a b = contract Jform p' a b := by
  obtain ⟨s0, s1, s2⟩ := IK.sum_filter_list (M := F) p
  obtain ⟨s0', s1', s2'⟩ := IK.sum_filter_list (M := F) p'
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [listSum_apply, listSum_apply, s0, s0'] at h0
  rw [listSum_apply, listSum_apply, s1, s1'] at h1
  rw [listSum_apply, listSum_apply, s2, s2'] at h2
  simp only [contract, Jform, Fintype.sum_sum_type]
  rcases a with i | i | i <;> rcases b with j | j | j <;> simp [altExtend, h0, h1, h2]

theorem contract_J_zero (p : Idx m₁ m₂ m₃ → F) (h : ∀ l, listSum l p = 0) (a b : Idx m₁ m₂ m₃) :
    contract Jform p a b = 0 := by
  rw [contract_J_congr p 0 (fun l => by rw [h l, map_zero])]
  simp [contract]

/-- `altExtend (b_i + b_j + b_k − K) = altExtend (−K) + (b_a + b_b + b_c) J` -/
theorem Sexp_entry [Algebra ℝ F] (T : Trio m₁ m₂ m₃) (a b c : Idx m₁ m₂ m₃) :
    T.Sexp (F := F) a b c = T.Sneg (F := F) a b c +
      algebraMap ℝ F (T.startOf a + T.startOf b + T.startOf c) * (Jform : Idx m₁ m₂ m₃ → _ → _ → F) a b c := by
  rcases a with i | i | i <;> rcases b with j | j | j <;> rcases c with k | k | k <;>
    simp [Trio.Sexp, Trio.Sneg, Jform, altExtend, Trio.startOf, map_add, map_sub] <;> ring

/-- **on `E`, `ι_v S_exp = ι_v S_neg + ι_{b·v} J`** -/
theorem contract_Sexp [Algebra ℝ F] (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → F)
    (hv : ∀ l, listSum l v = 0) (a b : Idx m₁ m₂ m₃) :
    contract (T.Sexp (F := F)) v a b = contract (T.Sneg (F := F)) v a b +
      contract Jform (fun u => algebraMap ℝ F (T.startOf u) * v u) a b := by
  have hJ := contract_J_zero v hv a b
  simp only [contract, Sexp_entry, mul_add, Finset.sum_add_distrib, map_add, add_mul] at hJ ⊢
  have e2 : ∑ u, v u * (algebraMap ℝ F (T.startOf a) * Jform u a b) +
      ∑ u, v u * (algebraMap ℝ F (T.startOf b) * Jform u a b) = 0 := by
    have : ∀ c : F, ∑ u, v u * (c * Jform u a b) = c * ∑ u, v u * Jform u a b := fun c => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [this, this, hJ, mul_zero, mul_zero, add_zero]
  have e1 : ∑ u, v u * (algebraMap ℝ F (T.startOf u) * Jform u a b) =
      ∑ u, algebraMap ℝ F (T.startOf u) * v u * Jform u a b :=
    Finset.sum_congr rfl fun u _ => by ring
  rw [← e1]
  linear_combination e2

end PI

end S3
