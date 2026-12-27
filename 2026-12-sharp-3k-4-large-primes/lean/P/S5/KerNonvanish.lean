import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Analysis.Complex.Basic

/-!
# S5/KerNonvanish — a polynomial not divisible by `u = Σ_{a∈s} x_a` is nonzero somewhere on `u = 0`

Used in focalroots.md l.58–59 ("for generic `X` … `B(X(t)) ≠ 0` at each `t ∈ S`, by `u ∤ B`").
Proof: the substitution `φ : x_{a₀} ↦ x_{a₀} − u` is the identity modulo `u`, so `u ∣ B − φ(B)`; if `B`
vanished on `u = 0` then `φ(B)`, whose values are values of `B` on `u = 0`, would vanish everywhere,
hence be `0` (`MvPolynomial.funext`), and `u ∣ B`.
-/

open MvPolynomial

noncomputable section

namespace Circle.S5

variable {σ : Type*} [DecidableEq σ]

theorem exists_ker_eval_ne_zero (s : Finset σ) (B : MvPolynomial σ ℂ)
    (h : ¬ (∑ a ∈ s, X a : MvPolynomial σ ℂ) ∣ B) :
    ∃ v : σ → ℂ, ∑ a ∈ s, v a = 0 ∧ eval v B ≠ 0 := by
  set u : MvPolynomial σ ℂ := ∑ a ∈ s, X a with hu
  by_contra hall
  push Not at hall
  rcases s.eq_empty_or_nonempty with hs | ⟨a₀, ha₀⟩
  · apply h
    have hB : B = 0 := MvPolynomial.funext fun x => by
      rw [map_zero]; exact hall x (by simp [hs])
    rw [hB]; exact dvd_zero _
  · let g : σ → MvPolynomial σ ℂ := fun b => if b = a₀ then X a₀ - u else X b
    let φ := aeval (R := ℂ) g
    -- `u ∣ B - φ B`
    have h1 : u ∣ B - φ B := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have : (Ideal.Quotient.mkₐ ℂ (Ideal.span {u})).comp φ = Ideal.Quotient.mkₐ ℂ (Ideal.span {u}) := by
        rw [comp_aeval]
        refine MvPolynomial.algHom_ext fun b => ?_
        simp only [aeval_X, g]
        split_ifs with hb
        · subst hb
          rw [map_sub, sub_eq_self, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_span_singleton_self u
        · rfl
      have h2 := congrArg (fun ψ => ψ B) this
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
      exact h2.symm
    -- `φ B = 0`
    have h3 : φ B = 0 := MvPolynomial.funext fun y => by
      rw [map_zero, ← coe_aeval_eq_eval]
      change aeval y (aeval g B) = 0
      rw [comp_aeval_apply]
      refine hall _ ?_
      have hsum : ∀ b, aeval y (g b) = y b - if b = a₀ then ∑ a ∈ s, y a else 0 := by
        intro b
        simp only [g, hu]
        split_ifs with hb
        · subst hb; simp
        · simp
      simp only [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq', ha₀, ite_true, sub_self]
    apply h
    have h4 : B - φ B = B := by rw [h3, sub_zero]
    rw [h4] at h1
    exact h1

end Circle.S5
