import P.S5.GenIrred
import Mathlib.Algebra.Polynomial.Derivation

/-!
# Mono/SimpleChain — chain rule for derivations through `aeval`, evaluation at a point

Tools for the simple tangency (`SimplePointInput`): `D (aeval h g) = Σ_i aeval h (∂_i g) · D (h i)` for
any derivation `D`, and evaluation of `aeval h g` when every `h i` takes a constant value.
-/

open Polynomial

noncomputable section

namespace Circle.Mono

/-- **chain rule**: a derivation applied to `g(h)` -/
theorem derivation_aeval {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
    [DecidableEq σ] (D : Derivation R A A) (h : σ → A) (g : MvPolynomial σ R) :
    D (MvPolynomial.aeval h g) =
      ∑ i, MvPolynomial.aeval h (MvPolynomial.pderiv i g) * D (h i) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    have e : ∀ j, MvPolynomial.aeval h (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * D (h j) =
        h i * (MvPolynomial.aeval h (MvPolynomial.pderiv j p) * D (h j)) +
          (if i = j then MvPolynomial.aeval h p * D (h i) else 0) := by
      intro j
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases hj : i = j
      · subst hj; simp; ring
      · simp [Ne.symm hj, hj]; ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq Finset.univ i]
    simp only [Finset.mem_univ, ite_true]
    ring

/-- the chain rule for `Polynomial.derivative` -/
theorem derivative_aeval_mv {S σ : Type*} [CommRing S] [Fintype σ] [DecidableEq σ] {k : Type*}
    [CommRing k] [Algebra k S] (h : σ → S[X]) (g : MvPolynomial σ k) :
    derivative (MvPolynomial.aeval h g) =
      ∑ i, MvPolynomial.aeval h (MvPolynomial.pderiv i g) * derivative (h i) := by
  have := derivation_aeval ((Polynomial.derivative' (R := S)).restrictScalars k) h g
  simpa using this

/-- evaluating `g(h)` at `x`: `g(h(x))` -/
theorem eval_aeval_mv {S σ : Type*} [CommRing S] {k : Type*} [CommRing k] [Algebra k S]
    (h : σ → S[X]) (g : MvPolynomial σ k) (x : S) :
    (MvPolynomial.aeval h g).eval x = MvPolynomial.aeval (fun i => (h i).eval x) g := by
  have := congrArg (fun F : MvPolynomial σ k →ₐ[k] S => F g)
    (MvPolynomial.comp_aeval (R := k) h ((Polynomial.aeval x).restrictScalars k))
  simpa using this

/-- `aeval` at constants is the constant of the evaluation -/
theorem aeval_C_eq_C_eval {τ σ : Type*} {k : Type*} [CommRing k] (p : σ → k) (g : MvPolynomial σ k) :
    MvPolynomial.aeval (fun i => (MvPolynomial.C (p i) : MvPolynomial τ k)) g =
      MvPolynomial.C (MvPolynomial.eval p g) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

end Circle.Mono
