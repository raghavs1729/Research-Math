import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# S5/SymTransfer — symmetric functions of the roots, uniformly in the specialization

For a symmetric `S ∈ R[y_1, …, y_N]` and `P ∈ R[X]` of degree `N` there are `g ∈ R` and `D` such that for
every field `F`, ring hom `ψ : R → F` with `ψ(lc P) ≠ 0` and enumeration `ρ` of the roots of `P^ψ`,
`S^ψ(ρ) · ψ(lc P)^D = ψ(g)` (fundamental theorem of symmetric polynomials, `esymmAlgHom_surjective`,
and Vieta, `coeff_eq_esymm_roots_of_card`). Used for (S) of `MonodromyTransfer`: the same `g` serves
the generic point (roots in the splitting field) and every specialization `ξ` (roots in `ℂ`).
-/

open Polynomial

noncomputable section

namespace Circle.S5c

variable {R : Type*} [CommRing R]

/-- `ε_k = (-1)^k P_{N−k}` -/
def epsC (P : R[X]) (N k : ℕ) : R := (-1) ^ k * P.coeff (N - k)

theorem sym_transfer {N : ℕ} (S : MvPolynomial (Fin N) R) (hS : S.IsSymmetric) (P : R[X])
    (hN : P.natDegree = N) :
    ∃ (g : R) (D : ℕ), ∀ (F : Type) [Field F] (ψ : R →+* F) (ρ : Fin N → F),
      ψ P.leadingCoeff ≠ 0 → Multiset.map ρ Finset.univ.val = (P.map ψ).roots →
      MvPolynomial.eval ρ (S.map ψ) * ψ P.leadingCoeff ^ D = ψ g := by
  classical
  obtain ⟨Φ, hΦ⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin N) R (n := N)
    (le_of_eq (Fintype.card_fin N)) ⟨S, hS⟩
  have hΦ' : MvPolynomial.aeval (fun i : Fin N => MvPolynomial.esymm (Fin N) R ((i : ℕ) + 1)) Φ = S := by
    rw [← MvPolynomial.esymmAlgHom_apply, hΦ]
  set D := Φ.totalDegree
  refine ⟨∑ c ∈ Φ.support, Φ.coeff c * (∏ i : Fin N, epsC P N ((i : ℕ) + 1) ^ c i) *
    P.leadingCoeff ^ (D - ∑ i : Fin N, c i), D, ?_⟩
  intro F _ ψ ρ hlc hroots
  have hdeg : (P.map ψ).natDegree = N := by rw [natDegree_map_of_leadingCoeff_ne_zero ψ hlc, hN]
  have hcard : Multiset.card (P.map ψ).roots = (P.map ψ).natDegree := by
    rw [← hroots, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, hdeg]
  have hlc' : (P.map ψ).leadingCoeff = ψ P.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero ψ hlc
  have hes : ∀ i : Fin N, MvPolynomial.eval₂ ψ ρ (MvPolynomial.esymm (Fin N) R ((i : ℕ) + 1)) =
      ψ (epsC P N ((i : ℕ) + 1)) / ψ P.leadingCoeff := by
    intro i
    rw [← MvPolynomial.eval_map, MvPolynomial.map_esymm]
    have h1 : MvPolynomial.eval ρ (MvPolynomial.esymm (Fin N) F ((i : ℕ) + 1)) =
        (P.map ψ).roots.esymm ((i : ℕ) + 1) := by
      rw [← hroots]
      exact MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin N) F ((i : ℕ) + 1) ρ
    rw [h1]
    have hk : N - (i + 1) ≤ (P.map ψ).natDegree := by rw [hdeg]; omega
    have hv := coeff_eq_esymm_roots_of_card hcard hk
    rw [hdeg, show N - (N - (i + 1)) = i + 1 by omega, hlc', coeff_map] at hv
    rw [epsC, map_mul, map_pow, map_neg, map_one, hv]
    field_simp
    have h2 : ((-1 : F) ^ ((i : ℕ) + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [h2, mul_one]
  have h1 : MvPolynomial.eval ρ (S.map ψ) =
      MvPolynomial.eval₂ ψ (fun i : Fin N => ψ (epsC P N ((i : ℕ) + 1)) / ψ P.leadingCoeff) Φ := by
    rw [MvPolynomial.eval_map, ← hΦ', MvPolynomial.aeval_eq_bind₁]
    have := MvPolynomial.eval₂Hom_bind₁ ψ ρ (fun i : Fin N => MvPolynomial.esymm (Fin N) R ((i : ℕ) + 1)) Φ
    simp only [MvPolynomial.coe_eval₂Hom] at this
    rw [this]
    congr 1
    funext i
    exact hes i
  rw [h1, MvPolynomial.eval₂_eq', Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcD : (∑ i, c i) ≤ D := by
    have := MvPolynomial.le_totalDegree hc
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  rw [map_mul, map_mul, map_prod]
  simp only [map_pow, div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hpow : ψ P.leadingCoeff ^ D = ψ P.leadingCoeff ^ (∑ i, c i) *
      ψ P.leadingCoeff ^ (D - ∑ i, c i) := by rw [← pow_add, Nat.add_sub_cancel' hcD]
  rw [hpow]
  field_simp

end Circle.S5c
