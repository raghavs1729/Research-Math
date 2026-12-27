import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel

/-!
# QA/SU — `lem:w3-simple`, last sentence (w3-mono.tex l.48–52)

**Statement** (`commutant_su`). A complex `n × n` matrix commuting with every traceless skew-Hermitian matrix
is scalar.  (Proof as in the source: `E_jk − E_kj` and `i(E_jk + E_kj)` lie in `su(n)`, so `A` commutes with
every `E_jk`, `j ≠ k`.)
-/

open Matrix

namespace QA

/-- the Lie algebra `su(n)` as a set of matrices -/
def suSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) := {X | Xᴴ = -X ∧ X.trace = 0}

theorem conjTranspose_single' {n : ℕ} (i j : Fin n) (a : ℂ) :
    (single i j a)ᴴ = single j i (star a) := by
  ext k l
  simp only [conjTranspose_apply, single_apply]
  by_cases h1 : j = k <;> by_cases h2 : i = l <;> simp [h1, h2]

theorem commutant_su {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : ∀ X ∈ suSet n, Commute X A) :
    A ∈ Set.range (Matrix.scalar (Fin n)) := by
  refine mem_range_scalar_of_commute_single fun j k hjk => ?_
  have h1 := h (single j k 1 - single k j 1) ⟨by
      ext a b
      simp only [conjTranspose_apply, sub_apply, neg_apply, single_apply, star_sub]
      by_cases h1 : j = a <;> by_cases h2 : k = b <;> by_cases h3 : k = a <;> by_cases h4 : j = b <;>
        simp_all,
    by simp [trace_sub, trace_single_eq_of_ne _ _ _ hjk, trace_single_eq_of_ne _ _ _ (Ne.symm hjk)]⟩
  have h2 := h (single j k Complex.I + single k j Complex.I) ⟨by
      ext a b
      simp only [conjTranspose_apply, add_apply, neg_apply, single_apply, star_add]
      by_cases h1 : j = a <;> by_cases h2 : k = b <;> by_cases h3 : k = a <;> by_cases h4 : j = b <;>
        simp_all,
    by simp [trace_add, trace_single_eq_of_ne _ _ _ hjk, trace_single_eq_of_ne _ _ _ (Ne.symm hjk)]⟩
  have e : single j k (1 : ℂ) = (1 / 2 : ℂ) • ((single j k 1 - single k j 1) +
      (-Complex.I) • (single j k Complex.I + single k j Complex.I)) := by
    ext a b
    simp only [smul_apply, add_apply, sub_apply, single_apply, smul_eq_mul]
    by_cases h1 : j = a <;> by_cases h2 : k = b <;> by_cases h3 : k = a <;> by_cases h4 : j = b <;>
      simp_all <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  show Commute (single j k 1) A
  rw [e]
  exact ((h1.add_left (h2.smul_left _)).smul_left _)

end QA
