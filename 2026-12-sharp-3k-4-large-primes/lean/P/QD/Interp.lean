import Mathlib

/-!
# QD/Interp — coefficients of a polynomial from its values at complex points

`coeff_mem_of_eval_mem`: if every value of `F ∈ K[c₁, …, c_r]` (`K` a field containing `ℂ`) at a point of `ℂ^r`
lies in a `ℂ`-subspace `W` of `K`, so does every coefficient. (A linear functional vanishing on `W` turns `F`
into a complex polynomial vanishing on `ℂ^r`.)
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

variable {σ K : Type*} [Field K] [Algebra ℂ K]

/-- apply a `ℂ`-linear functional to the coefficients -/
def coeffMap (g : K →ₗ[ℂ] ℂ) (F : MvPolynomial σ K) : MvPolynomial σ ℂ :=
  ∑ d ∈ F.support, monomial d (g (F.coeff d))

theorem coeff_coeffMap (g : K →ₗ[ℂ] ℂ) (F : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (coeffMap g F).coeff m = g (F.coeff m) := by
  classical
  rw [coeffMap, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem eval_coeffMap (g : K →ₗ[ℂ] ℂ) (c₀ : σ → ℂ) (F : MvPolynomial σ K) :
    eval c₀ (coeffMap g F) = g (eval (fun j => algebraMap ℂ K (c₀ j)) F) := by
  rw [coeffMap, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial]
  have h2 : (∏ i ∈ d.support, (algebraMap ℂ K (c₀ i)) ^ d i) =
      algebraMap ℂ K (∏ i ∈ d.support, c₀ i ^ d i) := by
    rw [map_prod]; simp [map_pow]
  rw [h2, mul_comm (F.coeff d), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **coefficients from values**: values at all points of `ℂ^r` in `W` force all coefficients into `W` -/
theorem coeff_mem_of_eval_mem (W : Submodule ℂ K) (F : MvPolynomial σ K)
    (h : ∀ c₀ : σ → ℂ, eval (fun j => algebraMap ℂ K (c₀ j)) F ∈ W) (m : σ →₀ ℕ) : F.coeff m ∈ W := by
  by_contra hm
  have hq : W.mkQ (F.coeff m) ≠ 0 := by
    rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hq
  set g : K →ₗ[ℂ] ℂ := f ∘ₗ W.mkQ
  have h0 : coeffMap g F = 0 := by
    apply MvPolynomial.funext
    intro c₀
    rw [eval_coeffMap, map_zero]
    show f (W.mkQ _) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 (h c₀), map_zero]
  apply hf
  have := congrArg (fun P => P.coeff m) h0
  rw [coeff_coeffMap] at this
  simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at this
  exact this

end Circle.QD
