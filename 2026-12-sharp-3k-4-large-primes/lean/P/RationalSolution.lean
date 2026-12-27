import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Leaf (g): a rational linear system solvable over ℝ is solvable over ℚ

PROOF.md l.48–57 and minimuminputs.md l.13–20 (blueprint item B1.10): "there is a rational solution by
linear elimination". Exact statement: for `A : Matrix m n ℚ`, `b : m → ℚ`, if some `x : n → ℝ`
satisfies `(A.map (↑)) *ᵥ x = (↑) ∘ b`, then some `y : n → ℚ` satisfies `A *ᵥ y = b`.
Proof via a `ℚ`-linear retraction `ℝ → ℚ` (no rank-under-field-extension lemma is needed; that
lemma is absent from mathlib at this commit).
-/

open Matrix

theorem exists_rat_solution {m n : Type*} [Fintype n] (A : Matrix m n ℚ) (b : m → ℚ)
    (x : n → ℝ) (hx : (A.map ((↑) : ℚ → ℝ)) *ᵥ x = fun i => (b i : ℝ)) :
    ∃ y : n → ℚ, A *ᵥ y = b := by
  -- the inclusion `ℚ → ℝ` as a `ℚ`-linear map, and a left inverse `g`
  let f : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  have hf : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.2 fun a b h => by simpa [f] using h
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  have hgq : ∀ q : ℚ, g (q : ℝ) = q := fun q => by
    have := congrArg (fun φ => φ q) hg
    simpa [f] using this
  refine ⟨fun j => g (x j), funext fun i => ?_⟩
  have hi := congrFun hx i
  simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢
  have : g (∑ j, (A i j : ℝ) * x j) = ∑ j, A i j * g (x j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (A i j : ℝ) * x j = A i j • x j by rw [Rat.smul_def]]
    rw [map_smul, smul_eq_mul]
  rw [← this, hi, hgq]
