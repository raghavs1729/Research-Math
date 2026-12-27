import P.Fuchs.GenRank
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Genericity bookkeeping for B3.1

* `eval_sumAlgEquiv`: evaluating the iterated polynomial is evaluating at the joined point;
* `exists_slice`: a nonzero polynomial in `(p, y)` has a nonzero coefficient `c(y)` such that for
  `c(y) ≠ 0` the polynomial in `p` at fixed `y` is nonzero;
* `eval_aeval'`: evaluation after substitution.
-/

open MvPolynomial

noncomputable section

namespace S3

theorem eval_sumAlgEquiv {α β : Type*} (q : MvPolynomial (α ⊕ β) ℂ) (p : α → ℂ) (y : β → ℂ) :
    eval p (map (eval y) (sumAlgEquiv ℂ α β q)) = eval (Sum.elim p y) q := by
  have : (eval p).comp ((map (eval y)).comp (sumAlgEquiv ℂ α β : MvPolynomial (α ⊕ β) ℂ →+*
      MvPolynomial α (MvPolynomial β ℂ))) = eval (Sum.elim p y) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [sumAlgEquiv_C_inl]
    · intro i
      rcases i with a | b
      · simp [sumAlgEquiv_X_inl]
      · simp [sumAlgEquiv_X_inr]
  exact congrArg (fun f : MvPolynomial (α ⊕ β) ℂ →+* ℂ => f q) this

theorem exists_slice {α β : Type*} {q : MvPolynomial (α ⊕ β) ℂ} (hq : q ≠ 0) :
    ∃ c : MvPolynomial β ℂ, c ≠ 0 ∧ ∀ y : β → ℂ, eval y c ≠ 0 →
      ∃ q' : MvPolynomial α ℂ, q' ≠ 0 ∧ ∀ p, eval p q' = eval (Sum.elim p y) q := by
  classical
  set Q := sumAlgEquiv ℂ α β q
  have hQ : Q ≠ 0 := fun h => hq ((sumAlgEquiv ℂ α β).injective (by rw [map_zero]; exact h))
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hQ
  refine ⟨Q.coeff s, hs, fun y hy => ⟨map (eval y) Q, fun h0 => hy ?_, fun p =>
    eval_sumAlgEquiv q p y⟩⟩
  have := congrArg (fun P : MvPolynomial α ℂ => P.coeff s) h0
  simpa [coeff_map] using this

theorem eval_aeval' {α γ : Type*} (φ : α → MvPolynomial γ ℂ) (q : MvPolynomial α ℂ) (z : γ → ℂ) :
    eval z (aeval φ q) = eval (fun a => eval z (φ a)) q := by
  have : (eval z).comp (aeval φ : MvPolynomial α ℂ →ₐ[ℂ] MvPolynomial γ ℂ).toRingHom =
      eval (fun a => eval z (φ a)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact congrArg (fun f : MvPolynomial α ℂ →+* ℂ => f q) this

/-- a nonzero polynomial stays nonzero under a substitution that reaches every point -/
theorem aeval_ne_zero {α γ : Type*} (φ : α → MvPolynomial γ ℂ) {q : MvPolynomial α ℂ}
    (hq : q ≠ 0) (hsurj : ∀ p : α → ℂ, ∃ z : γ → ℂ, ∀ a, eval z (φ a) = p a) :
    aeval φ q ≠ 0 := by
  obtain ⟨p, hp⟩ := Fuchs.exists_eval_ne_zero hq
  obtain ⟨z, hz⟩ := hsurj p
  intro h0
  have := eval_aeval' φ q z
  rw [h0, map_zero] at this
  apply hp
  have hpz : p = fun a => eval z (φ a) := funext fun a => (hz a).symm
  rw [hpz, ← this]

end S3
