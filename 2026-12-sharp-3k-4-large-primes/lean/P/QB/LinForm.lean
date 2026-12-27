import P.QB.ReducedFinal
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# QB/LinForm — the linear form `Σ_{v ∈ l} w^{k_v} x_v` is irreducible when some `k_v = 0`
(quarter/reduced.md l.90–91: "prime in the Laurent polynomial ring since a coefficient is a unit")

Over `ℂ[w]` (`MvPolynomial.optionEquivRight`) it is a polynomial of total degree one in the `x` with the
coefficient `1` at `x_{v₀}`: a factorization has a factor of degree `0`, a constant of `ℂ[w]` dividing `1`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- a polynomial over a domain of total degree one in which some variable has coefficient `1` -/
theorem irreducible_of_degree_one {σ A : Type*} [CommRing A] [IsDomain A] (L : MvPolynomial σ A)
    (hdeg : L.totalDegree ≤ 1) (a₀ : σ) (h1 : L.coeff (Finsupp.single a₀ 1) = 1) : Irreducible L := by
  have hL0 : L ≠ 0 := fun h => by simp [h] at h1
  have hdeg1 : 1 ≤ L.totalDegree := by
    have := le_totalDegree (p := L) (s := Finsupp.single a₀ 1)
      (mem_support_iff.2 (by rw [h1]; exact one_ne_zero))
    simpa using this
  have key : ∀ p q : MvPolynomial σ A, L = p * q → p.totalDegree = 0 → IsUnit p := by
    intro p q hpq hp
    rw [totalDegree_eq_zero_iff_eq_C] at hp
    rw [hpq, hp, coeff_C_mul] at h1
    rw [hp]
    exact (IsUnit.of_mul_eq_one _ h1).map C
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · obtain ⟨u, hu⟩ := hu
    have := totalDegree_mul_of_isDomain (f := (u : MvPolynomial σ A)) (g := ((u⁻¹ : _) : _))
      (Units.ne_zero u) (Units.ne_zero _)
    rw [Units.mul_inv, totalDegree_one, hu] at this
    omega
  · have hp : p ≠ 0 := fun h => hL0 (by rw [hpq, h, zero_mul])
    have hq : q ≠ 0 := fun h => hL0 (by rw [hpq, h, mul_zero])
    have := totalDegree_mul_of_isDomain hp hq
    rw [← hpq] at this
    rcases Nat.eq_zero_or_pos p.totalDegree with h | h
    · exact Or.inl (key p q hpq h)
    · right
      exact key q p (by rw [hpq, mul_comm]) (by omega)

/-- **the linear form is irreducible** -/
theorem linForm_irreducible' (l : Fin 3) (k : Idx m₁ m₂ m₃ → ℕ)
    (hk : ∃ a, listOf a = l ∧ k a = 0) : Irreducible (linForm l k) := by
  classical
  obtain ⟨a₀, ha₀, hk₀⟩ := hk
  let e := optionEquivRight ℂ (Idx m₁ m₂ m₃)
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  have he : e.toMulEquiv (linForm l k) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        C (Polynomial.X ^ k a) * X a := by
    change e (linForm l k) = _
    simp only [linForm, map_sum, map_mul, map_pow, e, optionEquivRight_X_none,
      optionEquivRight_X_some]
  rw [he]
  refine irreducible_of_degree_one _ ?_ a₀ ?_
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
  · rw [coeff_sum, Finset.sum_eq_single a₀]
    · rw [coeff_C_mul, coeff_X_same, hk₀, pow_zero, one_mul]
    · intro b _ hb
      rw [coeff_C_mul, coeff_X, if_neg, mul_zero]
      intro h
      exact hb (Finsupp.single_left_injective one_ne_zero h).symm
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a₀, ha₀⟩) h

end Circle.QB
