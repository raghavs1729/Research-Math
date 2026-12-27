import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rational approximation preserving all rational linear relations

`exists_rat_map`: for finitely many reals `x i` and `ε > 0` there is a `ℚ`-linear map `φ : ℝ → ℚ`
fixing `ℚ` with `|φ (x i) − x i| < ε`. Every rational linear relation among the `x i` then holds
among the `φ (x i)`. (Construction: a `ℚ`-basis of `ℝ` extending `{1}`; send `1` to `1` and every
other basis vector to a rational within `δ` of it.)
-/

open Finset

namespace BridgePlan.Contact

theorem exists_rat_map {ι : Type*} [Fintype ι] (x : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, (∀ q : ℚ, φ (q : ℝ) = q) ∧ ∀ i, |(φ (x i) : ℝ) - x i| < ε := by
  classical
  have hli : LinearIndepOn ℚ id ({1} : Set ℝ) := (linearIndepOn_singleton_iff ℚ).2 one_ne_zero
  let S := hli.extend (Set.subset_univ _)
  let B : Module.Basis S ℚ ℝ := Module.Basis.extend hli
  have h1S : (1 : ℝ) ∈ S := Module.Basis.subset_extend hli rfl
  -- the coordinate mass of the `x i`
  set K : ℝ := ∑ i, ∑ b ∈ (B.repr (x i)).support, |((B.repr (x i)) b : ℝ)|
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  set δ := ε / (K + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hr : ∀ b : S, ∃ q : ℚ, |(b : ℝ) - q| < δ := fun b => exists_rat_near _ hδ
  choose r hr using hr
  let f : S → ℚ := fun b => if (b : ℝ) = 1 then 1 else r b
  set φ := B.constr ℚ f
  have hB : ∀ b : S, B b = b := fun b => Module.Basis.extend_apply_self hli b
  have hφb : ∀ b : S, |(φ (B b) : ℝ) - B b| < δ := by
    intro b
    rw [B.constr_basis]
    simp only [f]
    split_ifs with h
    · rw [hB, h]; simp [hδ]
    · rw [hB, abs_sub_comm]; exact hr b
  have hφ1 : φ 1 = 1 := by
    have : B ⟨1, h1S⟩ = 1 := hB _
    rw [← this, B.constr_basis]; simp [f]
  refine ⟨φ, fun q => ?_, fun i => ?_⟩
  · rw [show (q : ℝ) = q • (1 : ℝ) by rw [Rat.smul_def, mul_one], map_smul, hφ1, smul_eq_mul,
      mul_one]
  · -- expand `x i` in the basis
    set c := B.repr (x i)
    have hx : x i = ∑ b ∈ c.support, c b • B b := by
      conv_lhs => rw [← B.linearCombination_repr (x i)]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hφx : (φ (x i) : ℝ) - x i = ∑ b ∈ c.support, (c b : ℝ) * ((φ (B b) : ℝ) - B b) := by
      conv_lhs => rw [hx]
      rw [map_sum, Rat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, smul_eq_mul, Rat.cast_mul, Rat.smul_def]; ring
    have hci : ∑ b ∈ c.support, |(c b : ℝ)| ≤ K :=
      Finset.single_le_sum (f := fun i => ∑ b ∈ (B.repr (x i)).support, |((B.repr (x i)) b : ℝ)|)
        (fun i _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
    rw [hφx]
    calc |∑ b ∈ c.support, (c b : ℝ) * ((φ (B b) : ℝ) - B b)|
        ≤ ∑ b ∈ c.support, |(c b : ℝ) * ((φ (B b) : ℝ) - B b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ c.support, |(c b : ℝ)| * δ := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hφb b).le (abs_nonneg _)
      _ = δ * ∑ b ∈ c.support, |(c b : ℝ)| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _
      _ ≤ δ * K := mul_le_mul_of_nonneg_left hci hδ.le
      _ < ε := by
          simp only [δ]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith

end BridgePlan.Contact
