import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# S45/FocalLie — B4.1: the Serre consequences without Gabber–Kac (focaltriangular.md l.67–93)

The source gets `[b_i,[b_i,b_j]] = 0` (`b_i = [a_j,a_k]`, `i ≠ j`) from the loop realization of the
positive part of `A₂⁽¹⁾` (Chevalley–Serre presentation, Kac ch. 3, 7). It is an elementary
consequence of the relations `[a_i,[a_i,a_j]] = 0`, in any Lie algebra over a field with `2, 3`
invertible (`serre_b`), so no presentation theorem is needed.

`words_zero` is (3) of the source: `B_j B_i² = B_i² B_j = B_i B_j B_i = 0`, from `serre_b`, the
directness of the images and `B_i* = −B_i`; `cyc_comm`, `cyc_mul_cyc` are l.99–105.
-/

namespace Circle.S45

/-- `[b₁,[b₁,b₂]] = 0` for `b₁ = [a₂,a₃]`, `b₂ = [a₃,a₁]` -/
theorem serre_b (K : Type*) {L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    (a₁ a₂ a₃ : L)
    (h21 : ⁅a₂, ⁅a₂, a₁⁆⁆ = 0) (h23 : ⁅a₂, ⁅a₂, a₃⁆⁆ = 0)
    (h31 : ⁅a₃, ⁅a₃, a₁⁆⁆ = 0) (h32 : ⁅a₃, ⁅a₃, a₂⁆⁆ = 0) :
    ⁅⁅a₂, a₃⁆, ⁅⁅a₂, a₃⁆, ⁅a₃, a₁⁆⁆⁆ = 0 := by
  set b₁ := ⁅a₂, a₃⁆ with hb₁
  set b₂ := ⁅a₃, a₁⁆ with hb₂
  -- the operators `x₂ = ad a₂`, `x₃ = ad a₃`, `y = ad b₁`: `x₂ x₃ = x₃ x₂ + y`, `y` central
  have c23 : ∀ u : L, ⁅a₂, ⁅a₃, u⁆⁆ = ⁅a₃, ⁅a₂, u⁆⁆ + ⁅b₁, u⁆ := fun u => by
    rw [hb₁, lie_lie]; abel
  have hb2 : ⁅a₂, b₁⁆ = 0 := h23
  have hb3 : ⁅a₃, b₁⁆ = 0 := by rw [hb₁, ← lie_skew a₂ a₃, lie_neg, h32, neg_zero]
  have c2 : ∀ u : L, ⁅a₂, ⁅b₁, u⁆⁆ = ⁅b₁, ⁅a₂, u⁆⁆ := fun u => by
    rw [leibniz_lie, hb2, zero_lie, zero_add]
  have c3 : ∀ u : L, ⁅a₃, ⁅b₁, u⁆⁆ = ⁅b₁, ⁅a₃, u⁆⁆ := fun u => by
    rw [leibniz_lie, hb3, zero_lie, zero_add]
  have e3 : ⁅a₃, a₁⁆ = b₂ := rfl
  have e33 : ⁅a₃, b₂⁆ = 0 := h31
  have e22 : ⁅a₂, ⁅a₂, a₁⁆⁆ = 0 := h21
  -- `2 [b₁,b₂] = x₃ x₃ x₂ a₁` with sign, then a second application
  have k1 : ⁅a₃, ⁅a₃, ⁅a₂, a₁⁆⁆⁆ = (-2 : K) • ⁅b₁, b₂⁆ := by
    have s1 : ⁅a₃, ⁅a₂, a₁⁆⁆ = ⁅a₂, b₂⁆ - ⁅b₁, a₁⁆ := by rw [← e3, c23]; abel
    have s2 : ⁅a₃, ⁅a₂, b₂⁆⁆ = -⁅b₁, b₂⁆ := by
      have := c23 b₂; rw [e33, lie_zero] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    rw [s1, lie_sub, s2, c3, e3]; module
  have k2 : ⁅a₂, ⁅a₂, b₂⁆⁆ = (2 : K) • ⁅b₁, ⁅a₂, a₁⁆⁆ := by
    have s1 : ⁅a₂, b₂⁆ = ⁅a₃, ⁅a₂, a₁⁆⁆ + ⁅b₁, a₁⁆ := by rw [← e3, c23]
    rw [s1, lie_add, c23, e22, lie_zero, zero_add, c2]; module
  -- apply `x₃ x₃` to `k2`
  have k3 : ⁅a₃, ⁅a₃, ⁅a₂, ⁅a₂, b₂⁆⁆⁆⁆ = (2 : K) • ⁅b₁, ⁅b₁, b₂⁆⁆ := by
    have t1 : ⁅a₃, ⁅a₂, b₂⁆⁆ = -⁅b₁, b₂⁆ := by
      have := c23 b₂; rw [e33, lie_zero] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    have t2 : ⁅a₃, ⁅a₂, ⁅a₂, b₂⁆⁆⁆ = (-2 : K) • ⁅b₁, ⁅a₂, b₂⁆⁆ := by
      have := c23 ⁅a₂, b₂⁆
      rw [t1, lie_neg, c2] at this
      have h' : ⁅a₃, ⁅a₂, ⁅a₂, b₂⁆⁆⁆ = -⁅b₁, ⁅a₂, b₂⁆⁆ - ⁅b₁, ⁅a₂, b₂⁆⁆ := by
        rw [this]; abel
      rw [h']; module
    rw [t2, lie_smul, c3, t1, lie_neg]; module
  have k4 : ⁅a₃, ⁅a₃, ⁅a₂, ⁅a₂, b₂⁆⁆⁆⁆ = (-4 : K) • ⁅b₁, ⁅b₁, b₂⁆⁆ := by
    rw [k2, lie_smul, lie_smul, c3, c3, k1, lie_smul, smul_smul]; norm_num
  rw [k3] at k4
  have h6 : (6 : K) • ⁅b₁, ⁅b₁, b₂⁆⁆ = 0 := by
    have : (6 : K) • ⁅b₁, ⁅b₁, b₂⁆⁆ =
        (2 : K) • ⁅b₁, ⁅b₁, b₂⁆⁆ - (-4 : K) • ⁅b₁, ⁅b₁, b₂⁆⁆ := by module
    rw [this, k4, sub_self]
  exact (smul_eq_zero.1 h6).resolve_left (by norm_num)

section Operators

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

open Module

/-- (3) of focaltriangular.md, l.84–92 -/
theorem words_zero (B : Fin 3 → End K V) (ω : LinearMap.BilinForm K V)
    (hω : ∀ u, (∀ v, ω u v = 0) → u = 0) (hadj : ∀ i u v, ω (B i u) v = -ω u (B i v))
    (hind : iSupIndep fun i => LinearMap.range (B i))
    (hserre : ∀ i j, i ≠ j → ⁅B i, ⁅B i, B j⁆⁆ = 0) (i j : Fin 3) (hij : i ≠ j) :
    B j * B i * B i = 0 ∧ B i * B i * B j = 0 ∧ B i * B j * B i = 0 := by
  have hs : B i * (B i * B j - (2 : K) • (B j * B i)) + B j * B i * B i = 0 := by
    have := hserre i j hij
    rw [Ring.lie_def, Ring.lie_def] at this
    rw [← this, mul_sub, mul_sub, sub_mul, mul_smul_comm, two_smul, mul_assoc, mul_assoc]
    abel
  have h1 : B j * B i * B i = 0 := by
    ext u
    have hu := LinearMap.congr_fun hs u
    have hdis := (hind.pairwiseDisjoint hij)
    have hmem : (B j * B i * B i) u ∈ LinearMap.range (B i) := by
      refine ⟨-((B i * B j - (2 : K) • (B j * B i)) u), ?_⟩
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_right hu
    exact Submodule.disjoint_def.1 hdis _ hmem ⟨(B i * B i) u, by simp [mul_assoc]⟩
  have h2 : B i * B i * B j = 0 := by
    ext u
    refine hω _ fun v => ?_
    have : ω ((B i * B i * B j) u) v = -ω u ((B j * B i * B i) v) := by
      simp only [mul_apply_eq_comp, hadj, neg_neg]
    rw [this, h1]; simp
  refine ⟨h1, h2, ?_⟩
  have h3 : (2 : K) • (B i * B j * B i) = 0 := by
    have h4 : (2 : K) • (B i * B j * B i) = B i * B i * B j + B j * B i * B i -
        (B i * (B i * B j - (2 : K) • (B j * B i)) + B j * B i * B i) := by
      rw [mul_sub, mul_smul_comm, mul_assoc, mul_assoc]; abel
    rw [h4, hs, h1, h2]; simp
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

variable {A : Type*} [Ring A]

/-- `C = Σ_cyc B_i B_j B_k` commutes with every `B_i` once (3) holds -/
theorem cyc_comm (B : Fin 3 → A) (h : ∀ i j, i ≠ j → B i * B i * B j = 0 ∧ B j * B i * B i = 0 ∧
    B i * B j * B i = 0) (i : Fin 3) :
    Commute (B 0 * B 1 * B 2 + B 1 * B 2 * B 0 + B 2 * B 0 * B 1) (B i) := by
  have z1 : ∀ i j, i ≠ j → ∀ x, B i * (B i * (B j * x)) = 0 := fun i j hij x => by
    rw [← mul_assoc, ← mul_assoc, (h i j hij).1, zero_mul]
  have z2 : ∀ i j, i ≠ j → ∀ x, B i * (B j * (B i * x)) = 0 := fun i j hij x => by
    rw [← mul_assoc, ← mul_assoc, (h i j hij).2.2, zero_mul]
  have y1 : ∀ i j, i ≠ j → B i * (B j * B i) = 0 := fun i j hij => by
    rw [← mul_assoc]; exact (h i j hij).2.2
  have y2 : ∀ i j, i ≠ j → B j * (B i * B i) = 0 := fun i j hij => by
    rw [← mul_assoc]; exact (h i j hij).2.1
  rw [Commute, SemiconjBy]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, add_mul, mul_add, mul_assoc]
  · rw [y2 0 2 (by decide), y1 0 1 (by decide), z1 0 1 (by decide), z2 0 2 (by decide)]; simp
  · rw [y1 1 2 (by decide), y2 1 0 (by decide), z2 1 0 (by decide), z1 1 2 (by decide)]; simp
  · rw [y2 2 1 (by decide), y1 2 0 (by decide), z2 2 1 (by decide), z1 2 0 (by decide)]; simp

/-- `C D' = 0` -/
theorem cyc_mul_cyc (B : Fin 3 → A) (h : ∀ i j, i ≠ j → B i * B i * B j = 0 ∧
    B j * B i * B i = 0 ∧ B i * B j * B i = 0) :
    (B 0 * B 1 * B 2 + B 1 * B 2 * B 0 + B 2 * B 0 * B 1) *
      (B 0 * B 2 * B 1 + B 2 * B 1 * B 0 + B 1 * B 0 * B 2) = 0 := by
  have z1 : ∀ i j, i ≠ j → ∀ x, B i * (B i * (B j * x)) = 0 := fun i j hij x => by
    rw [← mul_assoc, ← mul_assoc, (h i j hij).1, zero_mul]
  have z2 : ∀ i j, i ≠ j → ∀ x, B i * (B j * (B i * x)) = 0 := fun i j hij x => by
    rw [← mul_assoc, ← mul_assoc, (h i j hij).2.2, zero_mul]
  simp only [add_mul, mul_add, mul_assoc]
  simp only [z1 0 2 (by decide), z1 1 0 (by decide), z1 2 1 (by decide), z2 0 1 (by decide), z2 1 2 (by decide), z2 2 0 (by decide), mul_zero,
    add_zero]

end Operators

end Circle.S45
