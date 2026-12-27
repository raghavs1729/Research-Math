import Mathlib

/-!
# Vanishing on a run of consecutive powers (spectralcover.md l.88–96)

B4.13 ("the Fourier decomposition"): "The polynomial `Σ_k r_k T^k` is nonzero ... and vanishes at all `T_s`
on the consecutive run `Ω'` of length `(1−a)Q`. Therefore more than `(1−a)Q` of its coefficients are
nonzero. Otherwise the consecutive evaluations on that support would contain an invertible Vandermonde
matrix times an invertible diagonal, since the numbers `exp(2πik/Q)` are distinct."

`CirclePlan.Poly.lt_card_support_of_eval_eq_zero`: over a field, if `ζ ≠ 0`, the powers `ζ^k` for `k` in
the support of `f` are pairwise distinct, `f ≠ 0`, and `f(ζ^{s₀+s}) = 0` for `s < N`, then `f` has more
than `N` nonzero coefficients.
-/

open Polynomial Matrix

namespace CirclePlan.Poly

theorem lt_card_support_of_eval_eq_zero {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0) {ζ : K}
    (hζ : ζ ≠ 0) (hinj : ∀ k ∈ f.support, ∀ k' ∈ f.support, ζ ^ k = ζ ^ k' → k = k')
    (s₀ N : ℕ) (hvan : ∀ s < N, f.eval (ζ ^ (s₀ + s)) = 0) : N < f.support.card := by
  classical
  by_contra hle
  push Not at hle
  set n := f.support.card
  set e : Fin n ≃ f.support := (f.support.equivFin).symm
  set z : Fin n → K := fun j => ζ ^ (e j : ℕ)
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun s j => z j ^ (s₀ + (s : ℕ))
  have hA : A = (vandermonde z)ᵀ * diagonal fun j => z j ^ s₀ := by
    ext s j
    simp [A, vandermonde_apply, diagonal, Matrix.mul_apply, pow_add, mul_comm]
  have hz : Function.Injective z := by
    intro i j hij
    have := hinj _ (e i).2 _ (e j).2 hij
    exact e.injective (Subtype.ext this)
  have hdet : A.det ≠ 0 := by
    rw [hA, det_mul, det_transpose, det_diagonal]
    refine mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hz) ?_
    exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (pow_ne_zero _ hζ)
  set v : Fin n → K := fun j => f.coeff (e j)
  have hv0 : v ≠ 0 := by
    have hn : 0 < n := Finset.card_pos.mpr (support_nonempty.mpr hf)
    intro h
    have := congrFun h ⟨0, hn⟩
    exact (mem_support_iff.mp (e ⟨0, hn⟩).2) this
  have hAv : A *ᵥ v = 0 := by
    funext s
    have hs : (s : ℕ) < N := lt_of_lt_of_le s.2 hle
    have h1 := hvan s hs
    rw [eval_eq_sum, Polynomial.sum_def] at h1
    rw [Pi.zero_apply, ← h1]
    simp only [mulVec, dotProduct, A, Matrix.of_apply, v, z]
    rw [← Finset.sum_coe_sort f.support]
    refine (Fintype.sum_equiv e _ _ fun j => ?_)
    rw [← pow_mul, ← pow_mul, mul_comm (e j : ℕ), mul_comm]
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hAv⟩)

end CirclePlan.Poly
