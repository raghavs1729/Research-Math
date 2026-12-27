import P.S45.AlgBranchCore
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# S45/BranchLibChain — chain rules for polynomial expressions (library)

* `BranchLib.deriv_aeval`: for a derivation `D` of a commutative `ℂ`-algebra,
  `D (P(y)) = Σ_j (∂_j P)(y) · D(y_j)`.
* `BranchLib.hasDerivAt_eval`: for functions `y_j` of one complex variable,
  `d/ds P(y(s)) = Σ_j (∂_j P)(y(s)) · y_j'(s)`.
* `BranchLib.toMv`: a polynomial in `T` over `ℂ[X_σ]` as a polynomial in `σ ⊕ ι` (`T ↦ X (inr j)`), its partial
  derivatives in the variables `inr j'` and its values.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace BranchLib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **chain rule for derivations** -/
theorem deriv_aeval {A : Type*} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (y : ι → A)
    (P : MvPolynomial ι ℂ) : D (aeval y P) = ∑ j, aeval y (pderiv j P) * D (y j) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P i h =>
    have key : ∀ j, aeval y (pderiv j (P * X i)) * D (y j) = y i * (aeval y (pderiv j P) * D (y j)) +
        aeval y P * (aeval y (pderiv j (X i : MvPolynomial ι ℂ)) * D (y j)) := by
      intro j; rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X]; ring
    classical
    have hsum : ∑ j, aeval y (pderiv j (X i : MvPolynomial ι ℂ)) * D (y j) = D (y i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne (Ne.symm hj), map_zero, zero_mul])
        (fun hi => absurd (Finset.mem_univ i) hi), pderiv_X_self, map_one, one_mul]
    rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← h,
      hsum, map_mul, aeval_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

omit [DecidableEq ι] in
/-- **chain rule along a complex line** -/
theorem hasDerivAt_eval (P : MvPolynomial ι ℂ) {y : ℂ → ι → ℂ} {y' : ι → ℂ} {s : ℂ}
    (hy : ∀ j, HasDerivAt (fun s => y s j) (y' j) s) :
    HasDerivAt (fun s => eval (y s) P) (∑ j, eval (y s) (pderiv j P) * y' j) s := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const s c
  | add P Q hP hQ =>
    have h := hP.add hQ
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact h
  | mul_X P i h =>
    have key : ∀ j, eval (y s) (pderiv j (P * X i)) * y' j =
        y s i * (eval (y s) (pderiv j P) * y' j) + eval (y s) P * (eval (y s) (pderiv j (X i)) * y' j) := by
      intro j; rw [pderiv_mul, map_add, map_mul, map_mul, eval_X]; ring
    classical
    have hsum : ∑ j, eval (y s) (pderiv j (X i : MvPolynomial ι ℂ)) * y' j = y' i := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne (Ne.symm hj), map_zero, zero_mul])
        (fun hi => absurd (Finset.mem_univ i) hi), pderiv_X_self, map_one, one_mul]
    classical
    rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    have h2 := h.mul (hy i)
    simp only [map_mul, eval_X]
    convert h2 using 1
    ring

variable {σ : Type*}

/-- a polynomial over `ℂ[X_σ]` in the variable `inr j` -/
def toMv (p : Polynomial (MvPolynomial σ ℂ)) (j : ι) : MvPolynomial (σ ⊕ ι) ℂ :=
  p.eval₂ (rename Sum.inl : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial (σ ⊕ ι) ℂ).toRingHom (X (Sum.inr j))

omit [Fintype ι] [DecidableEq ι] in
theorem pderiv_inr_rename (j : ι) (a : MvPolynomial σ ℂ) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ι) a) = 0 := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a o h => simp [h]

omit [Fintype ι] in
theorem pderiv_toMv (p : Polynomial (MvPolynomial σ ℂ)) (j j' : ι) :
    pderiv (Sum.inr j') (toMv p j) = if j' = j then toMv (Polynomial.derivative p) j else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [toMv, Polynomial.eval₂_add, map_add] at hp hq ⊢
    rw [hp, hq]; split_ifs <;> simp
  | monomial n a =>
    simp only [toMv, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, pderiv_mul, pderiv_inr_rename, zero_mul, zero_add, pderiv_pow]
    split_ifs with h
    · subst h
      rw [pderiv_X_self, map_mul, map_natCast]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel]; push_cast; ring
    · rw [pderiv_X_of_ne (by simpa using Ne.symm h)]
      simp

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_toMv {A : Type*} [CommRing A] [Algebra ℂ A] (y : σ ⊕ ι → A) (p : Polynomial (MvPolynomial σ ℂ))
    (j : ι) : aeval y (toMv p j) = p.eval₂ (aeval (y ∘ Sum.inl)).toRingHom (y (Sum.inr j)) := by
  show (aeval y).toRingHom (Polynomial.eval₂ _ _ p) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp
    · simp
  · simp

end BranchLib

end S45

end Circle
