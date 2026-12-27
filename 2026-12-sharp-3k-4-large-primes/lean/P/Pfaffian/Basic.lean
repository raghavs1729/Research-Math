import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Pfaffians: definition and row expansion (MISSING M5)

`Matrix.pf M` for a square matrix indexed by `Fin m`, defined by expansion along row `0`:
`pf M = ∑ⱼ (-1)^j M 0 (j+1) pf (M with rows and columns 0, j+1 removed)`, `pf` of the empty matrix
is `1`, of a `1 × 1` matrix `0`. Only the strict upper triangle of `M` is read; the definition is
meant for alternating matrices (`Matrix.IsAltMat`).
-/

open Finset

namespace Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- alternating (skew-symmetric with zero diagonal) square matrix -/
def IsAltMat {n : Type*} (M : Matrix n n R) : Prop := (∀ i, M i i = 0) ∧ ∀ i j, M j i = -M i j

/-- the index map deleting `0` and `j + 1` -/
def pfSkip {m : ℕ} (j : Fin (m + 1)) : Fin m → Fin (m + 2) := fun i => (j.succAbove i).succ

/-- the Pfaffian, by expansion along row `0` -/
def pf : {m : ℕ} → Matrix (Fin m) (Fin m) R → R
  | 0, _ => 1
  | 1, _ => 0
  | m + 2, M => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * M 0 j.succ * pf (M.submatrix (pfSkip j) (pfSkip j))

@[simp] theorem pf_zero (M : Matrix (Fin 0) (Fin 0) R) : pf M = 1 := rfl

@[simp] theorem pf_one (M : Matrix (Fin 1) (Fin 1) R) : pf M = 0 := rfl

/-- expansion along the first row -/
theorem pf_succ_succ {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    pf M = ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * M 0 j.succ *
      pf (M.submatrix (pfSkip j) (pfSkip j)) := rfl

theorem pf_two (M : Matrix (Fin 2) (Fin 2) R) : pf M = M 0 1 := by
  rw [pf_succ_succ]; simp

theorem pf_map (f : R →+* S) : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) R), pf (M.map f) = f (pf M)
  | 0, _ => by simp
  | 1, _ => by simp
  | m + 2, M => by
    rw [pf_succ_succ, pf_succ_succ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (M.map f).submatrix (pfSkip j) (pfSkip j) = (M.submatrix (pfSkip j) (pfSkip j)).map f
      from rfl, pf_map f]
    simp

/-- `pf (c • M) = c ^ (m / 2) * pf M` -/
theorem pf_smul (c : R) : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) R), pf (c • M) = c ^ (m / 2) * pf M
  | 0, _ => by simp
  | 1, _ => by simp
  | m + 2, M => by
    rw [pf_succ_succ, pf_succ_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (c • M).submatrix (pfSkip j) (pfSkip j) = c • M.submatrix (pfSkip j) (pfSkip j)
      from rfl, pf_smul c, show (m + 2) / 2 = m / 2 + 1 by omega]
    rw [show (c • M) 0 j.succ = c * M 0 j.succ from rfl]; ring

/-- Pfaffians of odd size vanish -/
theorem pf_of_odd : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) R), m % 2 = 1 → pf M = 0
  | 0, _, h => by simp at h
  | 1, _, _ => rfl
  | m + 2, M, h => by
    rw [pf_succ_succ]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [pf_of_odd _ (by omega), mul_zero]

end Matrix
