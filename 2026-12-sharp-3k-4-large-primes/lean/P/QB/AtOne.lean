import P.Circle.S4Defs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# QB/AtOne — specializing `w = 1` (Q39 inputs)

* `atOne_ne_zero`: a nonzero Laurent-primitive polynomial stays nonzero at `w = 1` (factor theorem over
  `MvPolynomial (Idx) ℂ` via `optionEquivLeft`);
* `atOne_isHomogeneous`: an `x`-homogeneous polynomial of `x`-degree `n` specializes to a homogeneous
  polynomial of degree `n`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

lemma atOne_eq_eval (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    atOne f = Polynomial.eval 1 (optionEquivLeft ℂ (Idx m₁ m₂ m₃) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [atOne, optionEquivLeft_C]
  | add p q hp hq =>
    simp only [atOne] at hp hq ⊢
    rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp =>
    rw [atOne, map_mul, ← atOne, hp, map_mul, Polynomial.eval_mul]
    rcases o with _ | a
    · simp [optionEquivLeft_X_none]
    · simp [optionEquivLeft_X_some]

/-- a nonzero Laurent-primitive polynomial is nonzero at `w = 1` -/
theorem atOne_ne_zero {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hp : LaurentPrimitive f) :
    atOne f ≠ 0 := by
  intro h0
  rw [atOne_eq_eval] at h0
  have hdvd := Polynomial.dvd_iff_isRoot.2 h0
  apply hp.2 1 one_ne_zero
  have := map_dvd (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm hdvd
  have h1 : (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm (Polynomial.X - Polynomial.C 1) =
      X none - C 1 := by
    rw [map_sub, ← optionEquivLeft_X_none, AlgEquiv.symm_apply_apply, ← map_one (C : ℂ →+* _),
      ← optionEquivLeft_C, AlgEquiv.symm_apply_apply]
  rw [h1, AlgEquiv.symm_apply_apply] at this
  exact this

/-- `x`-homogeneous of `x`-degree `n` specializes to homogeneous of degree `n` -/
theorem atOne_isHomogeneous {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {n : ℕ}
    (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n) : (atOne f).IsHomogeneous n := by
  classical
  rw [f.as_sum, atOne, map_sum]
  refine IsHomogeneous.sum _ _ _ fun c hc => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (c.prod fun i k => (Option.elim i 1 X : MvPolynomial (Idx m₁ m₂ m₃) ℂ) ^ k).IsHomogeneous
      (∑ i ∈ c.support, Option.elim i 0 (fun _ => c i)) := by
    apply IsHomogeneous.prod
    intro i _
    rcases i with _ | a
    · simpa using isHomogeneous_one (σ := Idx m₁ m₂ m₃) (R := ℂ)
    · simpa using (isHomogeneous_X ℂ a).pow (c (some a))
  have hdeg : (∑ i ∈ c.support, Option.elim i 0 (fun _ => c i)) = n := by
    calc (∑ i ∈ c.support, Option.elim i 0 (fun _ => c i))
        = ∑ i, Option.elim i 0 (fun _ => c i) :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            rw [Finsupp.notMem_support_iff.1 hi]; rcases i <;> rfl
      _ = ∑ a : Idx m₁ m₂ m₃, c (some a) := by rw [Fintype.sum_option]; simp
      _ = n := hn c hc
  have := (isHomogeneous_C (σ := Idx m₁ m₂ m₃) (f.coeff c)).mul hprod
  rwa [zero_add, hdeg] at this

/-- `w = 1` commutes with `∂/∂x_v` -/
theorem atOne_pderiv (v : Idx m₁ m₂ m₃) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    atOne (pderiv (some v) f) = pderiv v (atOne f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [atOne]
  | add p q hp hq =>
    simp only [atOne] at hp hq ⊢
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p o hp =>
    simp only [atOne] at hp ⊢
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, map_mul,
      aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rcases o with _ | a
    · simp [pderiv_X]
    · simp only [Option.elim, pderiv_X, Pi.single_apply, Option.some.injEq]
      split_ifs <;> simp

end Circle.QB
