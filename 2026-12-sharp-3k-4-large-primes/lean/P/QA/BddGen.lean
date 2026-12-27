import P.QA.Asym
import Mathlib.RingTheory.MvPolynomial.Basic
import P.Circle.Generic

/-!
# QA/BddGen — the generic point detects divisibility of all coefficients

`generic_coeff_dvd`: for `Q ∈ ℂ⟦X⟧[σ]`, if `X^q` divides the value of `Q` at `k₀ + X k₁` with `k₀` the generic point of
`ℂ(σ)` and `k₁` arbitrary (in `ℂ(σ)⟦X⟧`), then `X^q` divides every coefficient of `Q`. (The source: "if some coefficient
had a pole … along the inputs `x(s)`, whose values at `s = 0` are generic, the value would be unbounded".)
-/

open PowerSeries

noncomputable section

namespace QA

/-- division by `X^n` -/
def shiftN {R : Type*} [Semiring R] (n : ℕ) (a : R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun i => coeff (i + n) a

theorem shiftN_zero {R : Type*} [Semiring R] (n : ℕ) : shiftN n (0 : R⟦X⟧) = 0 := by ext; simp [shiftN]

theorem X_pow_mul_shiftN {R : Type*} [CommRing R] {n : ℕ} {a : R⟦X⟧} (h : (X : R⟦X⟧) ^ n ∣ a) :
    X ^ n * shiftN n a = a := by
  ext i
  rw [coeff_X_pow_mul']
  split_ifs with hi
  · simp [shiftN, Nat.sub_add_cancel hi]
  · exact (X_pow_dvd_iff.mp h i (by omega)).symm

variable {σ : Type*}

/-- **the generic point detects divisibility** -/
theorem generic_coeff_dvd (Q : MvPolynomial σ ℂ⟦X⟧) (k₁ : σ → (Circle.GenField σ ℂ)⟦X⟧) {q : ℕ}
    (h : (X : (Circle.GenField σ ℂ)⟦X⟧) ^ q ∣ MvPolynomial.eval₂ (PowerSeries.map (algebraMap ℂ (Circle.GenField σ ℂ)))
      (fun i => C (Circle.genPt i) + X * k₁ i) Q) :
    ∀ m, (X : ℂ⟦X⟧) ^ q ∣ Q.coeff m := by
  set E := MvPolynomial.eval₂Hom (PowerSeries.map (algebraMap ℂ (Circle.GenField σ ℂ)))
    (fun i => C (Circle.genPt i) + X * k₁ i)
  have key : ∀ n, n ≤ q → ∀ m, (X : ℂ⟦X⟧) ^ n ∣ Q.coeff m := by
    intro n
    induction n with
    | zero => intro _ m; simp
    | succ n ih =>
      intro hn m
      have hdiv := ih (by omega)
      set Q' : MvPolynomial σ ℂ⟦X⟧ := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (shiftN n) (shiftN_zero n) Q.coeff)
      have hQ' : ∀ m, Q'.coeff m = shiftN n (Q.coeff m) := fun m => rfl
      have hQ : Q = MvPolynomial.C (X ^ n) * Q' := by
        ext m
        rw [MvPolynomial.coeff_C_mul, hQ', X_pow_mul_shiftN (hdiv m)]
      have hE : E Q = X ^ n * E Q' := by
        conv_lhs => rw [hQ]
        rw [map_mul]
        simp [E]
      have h1 : (X : (Circle.GenField σ ℂ)⟦X⟧) ∣ E Q' := by
        have h2 : (X : (Circle.GenField σ ℂ)⟦X⟧) ^ n * X ∣ X ^ n * E Q' := by
          rw [← hE, ← pow_succ]; exact (pow_dvd_pow _ hn).trans h
        exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp h2
      have h3 : constantCoeff (E Q') = 0 := X_dvd_iff.mp h1
      -- the constant term of the value is the value of the constant terms at the generic point
      have h4 : (constantCoeff (R := Circle.GenField σ ℂ)).comp (E : MvPolynomial σ ℂ⟦X⟧ →+* _) =
          (algebraMap (MvPolynomial σ ℂ) (Circle.GenField σ ℂ)).comp
            (MvPolynomial.map (constantCoeff (R := ℂ))) := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
        · simp only [E, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
            MvPolynomial.map_C]
          rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
            ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
        · simp [E, Circle.genPt]
      have h5 := congrArg (fun f => f Q') h4
      simp only [RingHom.comp_apply] at h5
      rw [h3] at h5
      have h6 : MvPolynomial.map (constantCoeff (R := ℂ)) Q' = 0 :=
        IsFractionRing.injective (MvPolynomial σ ℂ) (Circle.GenField σ ℂ) (by rw [← h5, map_zero])
      have h7 := congrArg (fun p : MvPolynomial σ ℂ => p.coeff m) h6
      rw [MvPolynomial.coeff_map, hQ', MvPolynomial.coeff_zero] at h7
      have h8 : coeff n (Q.coeff m) = 0 := by simpa [shiftN] using h7
      rw [X_pow_dvd_iff]
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact X_pow_dvd_iff.mp (hdiv m) i hi
      · exact h8
  exact key q le_rfl

end QA
