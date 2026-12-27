import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# S45/PderivDvd — `p ∤ ∂_u p` when `∂_u p ≠ 0` (light imports; any field of characteristic zero)

A copy of the fact behind `not_dvd_pderiv` (`S45/Separate`) without that file's imports (which
import all of mathlib and so cannot be combined with the Pfaffian/Commuting chain, finding 3 of the cover argument).
Proof: `ℂ[σ] ≅ ℂ[σ ∖ u][x_u]` turns `∂_u` into `d/dx_u`, which lowers the degree.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace PD

variable {σ : Type*} [DecidableEq σ] {k : Type*} [Field k] [CharZero k]

/-- `ℂ[σ] ≅ ℂ[σ ∖ u][x_u]` -/
def eqU (u : σ) : MvPolynomial σ k ≃ₐ[k] Polynomial (MvPolynomial {b : σ // b ≠ u} k) :=
  (renameEquiv k (Equiv.optionSubtypeNe u).symm).trans (optionEquivLeft k {b : σ // b ≠ u})

theorem eqU_X_self (u : σ) : eqU (k := k) u (X u) = Polynomial.X := by simp [eqU]

theorem eqU_X_ne {u b : σ} (h : b ≠ u) : eqU (k := k) u (X b) = Polynomial.C (X ⟨b, h⟩) := by
  simp [eqU, Equiv.optionSubtypeNe_symm_of_ne h]

theorem eqU_C (u : σ) (c : k) : eqU u (C c) = Polynomial.C (C c) := by simp [eqU]

theorem eqU_pderiv (u : σ) (r : MvPolynomial σ k) :
    eqU u (pderiv u r) = Polynomial.derivative (eqU u r) := by
  induction r using MvPolynomial.induction_on with
  | C c => rw [pderiv_C, map_zero, eqU_C, Polynomial.derivative_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.derivative_add]
  | mul_X p o hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp, map_mul,
      Polynomial.derivative_mul]
    by_cases h : o = u
    · rw [h, pderiv_X_self, map_one, eqU_X_self, Polynomial.derivative_X]; ring
    · rw [pderiv_X_of_ne h, map_zero, eqU_X_ne h, Polynomial.derivative_C]; ring

/-- **`p ∤ ∂_u p` when `∂_u p ≠ 0`** -/
theorem not_dvd_pderiv {u : σ} {p : MvPolynomial σ k} (hp : pderiv u p ≠ 0) : ¬ p ∣ pderiv u p := by
  intro h
  have h' : eqU u p ∣ Polynomial.derivative (eqU u p) := by
    rw [← eqU_pderiv]; exact map_dvd _ h
  have hd : Polynomial.derivative (eqU u p) ≠ 0 := by
    rw [← eqU_pderiv]; exact (map_ne_zero_iff _ (eqU u).injective).2 hp
  have h1 := Polynomial.natDegree_le_of_dvd h' hd
  have hn : (eqU u p).natDegree ≠ 0 := fun h0 => hd (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
  have h2 := Polynomial.natDegree_derivative_lt (p := eqU u p) hn
  omega

/-- a polynomial involving `x_u` has `∂_u p ≠ 0` (copy of the lemma in `S45/PolePoint`, any field of
characteristic zero) -/
theorem pderiv_ne_zero_of_mem_vars {u : σ} {p : MvPolynomial σ k} (hu : u ∈ p.vars) :
    pderiv u p ≠ 0 := by
  classical
  obtain ⟨m, hm, hma⟩ := (mem_vars_iff_mem_support u).1 hu
  have hm1 : 1 ≤ m u := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hma)
  intro h0
  set m' : σ →₀ ℕ := m - Finsupp.single u 1 with hm'
  have h1 : (pderiv u p).coeff m' = 0 := by rw [h0]; simp
  rw [coeff_pderiv] at h1
  have e : m' + Finsupp.single u 1 = m := by
    ext o
    by_cases ho : o = u
    · subst ho; simp [m']; omega
    · simp [m', Ne.symm ho]
  rw [e] at h1
  have e2 : ((m' u : ℕ) : k) + 1 ≠ 0 := by
    have : ((m' u : ℕ) : k) + 1 = ((m' u + 1 : ℕ) : k) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  exact (mem_support_iff.1 hm) ((mul_eq_zero.1 h1).resolve_right e2)

end PD

end S45

end Circle
