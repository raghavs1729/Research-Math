import P.QA.PureRank
import P.QA.Pcov

/-!
# QA/PcovJ — the `J`-part of `ℒ(δ)` is `(u ⊗ I)ᵀ 𝔐 (u ⊗ I)` with commuting blocks

With `J(a, b, d) = ε(list a, list b, list d)` (`Jform`), `ι_z J = uᵀ [z̄]_× u` where `z̄_i` is the sum of the
coordinates of `z` on list `i`. So `ℒ_J(δ) = Uincᵀ 𝔐(X⁽⁰⁾, X⁽¹⁾, X⁽²⁾) Uinc` with
`X⁽ⁱ⁾ = x̄_i I + δ Σ_j ((ȳ_j)_i P_j + (ȳ'_j)_i Q_j)`; as the directions are projected onto their lists, the
`X⁽ⁱ⁾` commute (`P_j`, `Q_j` act on different factors for pairs on different lists).
-/

open Matrix Polynomial Circle

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ n₀ q : ℕ} {R : Type*} [CommRing R]

/-- `J` as an `R`-valued form -/
def JR (R : Type*) [CommRing R] : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R :=
  fun a b d => (eps (lst a) (lst b) (lst d) : R)

theorem Jform_eq_JR (a b d : Idx m₁ m₂ m₃) : (Circle.Jform a b d : ℂ) = JR ℂ a b d := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases d with d | d | d <;>
    simp [Circle.Jform, Circle.altExtend, JR, eps, lst]

/-- the sum of the coordinates on list `i` -/
def bar (i : Fin 3) (v : Idx m₁ m₂ m₃ → R) : R := ∑ u, if lst u = i then v u else 0

theorem ctrS_JR (z : Idx m₁ m₂ m₃ → R) (a b : Idx m₁ m₂ m₃) :
    ctrS (JR R) z a b = ∑ i, (eps i (lst a) (lst b) : R) * bar i z := by
  simp only [ctrS, JR, bar, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq]
  simp [mul_comm]

theorem bar_prjV (i i' : Fin 3) (v : Idx m₁ m₂ m₃ → R) : bar i (prjV i' v) = if i' = i then bar i v else 0 := by
  simp only [bar, prjV]
  split_ifs with h
  · subst h; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl
  · exact Finset.sum_eq_zero fun u _ => by split_ifs with h1 h2 <;> first | rfl | exact absurd (h2.symm.trans h1) h

/-- the summand of pair `j` in `X⁽ⁱ⁾` -/
def Aij (il : Fin n₀ → Fin 3) (k : PIn n₀ q → Idx m₁ m₂ m₃ → R) (i : Fin 3) (j : Fin n₀) :
    Matrix (Ax n₀) (Ax n₀) R[X] :=
  C (bar i (prjV (il j) (k (Sum.inr (Sum.inl (j, 0)))))) • PjM j +
    C (bar i (prjV (il j) (k (Sum.inr (Sum.inl (j, 1)))))) • QjM j

/-- `X⁽ⁱ⁾` -/
def Xi (il : Fin n₀ → Fin 3) (k : PIn n₀ q → Idx m₁ m₂ m₃ → R) (i : Fin 3) : Matrix (Ax n₀) (Ax n₀) R[X] :=
  C (bar i (k (Sum.inl ()))) • (1 : Matrix (Ax n₀) (Ax n₀) R[X]) + (X : R[X]) • ∑ j, Aij il k i j

theorem commute_Aij (il : Fin n₀ → Fin 3) (k : PIn n₀ q → Idx m₁ m₂ m₃ → R) {i i' : Fin 3} (hi : i ≠ i')
    (j j' : Fin n₀) : Commute (Aij il k i j) (Aij il k i' j') := by
  by_cases hj : j = j'
  · subst hj
    by_cases h : il j = i
    · have h' : il j ≠ i' := fun h' => hi (h.symm.trans h')
      simp only [Aij, bar_prjV, if_neg h', map_zero, zero_smul, add_zero]
      exact Commute.zero_right _
    · simp only [Aij, bar_prjV, if_neg h, map_zero, zero_smul, add_zero]
      exact Commute.zero_left _
  · unfold Aij
    simp only [PjM_eq, QjM_eq]
    refine Commute.add_left (Commute.add_right ?_ ?_) (Commute.add_right ?_ ?_) <;>
      exact Commute.smul_left (Commute.smul_right (Ej_comm hj _ _ _ _) _) _

theorem commute_Xi (il : Fin n₀ → Fin 3) (k : PIn n₀ q → Idx m₁ m₂ m₃ → R) (i i' : Fin 3) :
    Xi il k i * Xi il k i' = Xi il k i' * Xi il k i := by
  by_cases hi : i = i'
  · rw [hi]
  have hS : Commute (∑ j, Aij il k i j) (∑ j, Aij il k i' j) :=
    Commute.sum_left _ _ _ fun j _ => Commute.sum_right _ _ _ fun j' _ => commute_Aij il k hi j j'
  have : Commute (Xi il k i) (Xi il k i') := by
    unfold Xi
    refine Commute.add_left (Commute.add_right ?_ ?_) (Commute.add_right ?_ ?_)
    · exact Commute.smul_left (Commute.smul_right (Commute.one_left _) _) _
    · exact Commute.smul_left (Commute.one_left _) _
    · exact Commute.smul_right (Commute.one_right _) _
    · exact Commute.smul_left (Commute.smul_right hS _) _
  exact this.eq

/-- `u ⊗ I` -/
def Uinc (R : Type*) [CommRing R] (m₁ m₂ m₃ n₀ : ℕ) : Matrix (Fin 3 × Ax n₀) (Idx m₁ m₂ m₃ × Ax n₀) R[X] :=
  fun a b => if lst b.1 = a.1 ∧ a.2 = b.2 then 1 else 0

theorem conj_Uinc_apply (M : Matrix (Fin 3 × Ax n₀) (Fin 3 × Ax n₀) R[X]) (a b : Idx m₁ m₂ m₃ × Ax n₀) :
    ((Uinc R m₁ m₂ m₃ n₀)ᵀ * M * Uinc R m₁ m₂ m₃ n₀) a b = M (lst a.1, a.2) (lst b.1, b.2) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (lst b.1, b.2)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (lst a.1, a.2)]
    · simp [Uinc]
    · intro c _ hc
      rw [transpose_apply, Uinc, if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      exact hc (Prod.ext h1.symm h2)
    · simp
  · intro c _ hc
    rw [Uinc, if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    exact hc (Prod.ext h1.symm h2)
  · simp

/-- **`ℒ_J = Uincᵀ 𝔐 Uinc`** -/
theorem Lmat_JR (il : Fin n₀ → Fin 3) (k : PIn n₀ q → Idx m₁ m₂ m₃ → R) :
    Lmat il (JR R) k = (Uinc R m₁ m₂ m₃ n₀)ᵀ * Mf (Xi il k) * Uinc R m₁ m₂ m₃ n₀ := by
  refine Matrix.ext fun p p' => ?_
  rw [conj_Uinc_apply]
  simp only [Lmat, Mf, Xi, Aij, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply,
    Matrix.map_apply, ctrS_JR, smul_eq_mul, map_sum, map_mul, map_intCast, Finset.sum_mul, Finset.mul_sum,
    mul_add, Finset.sum_add_distrib, Matrix.one_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring) (congrArg₂ (· + ·) ?_ ?_) <;>
    (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

end Fuchs
