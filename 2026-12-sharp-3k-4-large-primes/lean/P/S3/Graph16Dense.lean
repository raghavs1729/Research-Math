import P.S3.Graph16Gen

/-!
# S3/Graph16Dense — a density principle for polynomials in `(v, t)`

`vanish_of_dense`: a polynomial `P(v, t)` that vanishes at all points `(v, t)` with `πv = projE' x` for `x` off a
proper algebraic set `c₂ = 0` and `q(v, t) ≠ 0` (one such point existing) is zero. (The points `(v, t, λ)` with
`x = πv + λ` cover a dense set.) Extracted from the proof of `pencil_poly`.
-/

open Matrix MvPolynomial Circle

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

theorem vanish_of_dense (c₂ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (q P : Rvt m₁ m₂ m₃)
    (hq0 : ∃ (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (x : Idx m₁ m₂ m₃ → ℂ), wOf pt = projE' x ∧ eval x c₂ ≠ 0 ∧
      eval pt q ≠ 0)
    (hP : ∀ (pt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (x : Idx m₁ m₂ m₃ → ℂ), wOf pt = projE' x → eval x c₂ ≠ 0 →
      eval pt q ≠ 0 → eval pt P = 0) : P = 0 := by
  classical
  obtain ⟨pt₀, x₀, hpx₀, hc₀, hq₀⟩ := hq0
  set xP : Idx m₁ m₂ m₃ → MvPolynomial ((Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3) ℂ :=
    fun a => rename Sum.inl (piV a) + X (Sum.inr (listOf a))
  set Q : MvPolynomial ((Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3) ℂ := aeval xP c₂ * rename Sum.inl q
  have eval_xP : ∀ z, (fun a => eval z (xP a)) = fun a => wOf (z ∘ Sum.inl) a + z (Sum.inr (listOf a)) := by
    intro z; funext a
    simp only [xP, map_add, eval_rename, eval_X, wOf]
  have hproj : ∀ z, projE' (fun a => eval z (xP a)) = wOf (z ∘ Sum.inl) := by
    intro z; rw [eval_xP]; exact projE'_add_const (listSum_wOf (z ∘ Sum.inl)) (fun l => z (Sum.inr l))
  have hQ : Q ≠ 0 := by
    intro h0
    set lam₀ : Fin 3 → ℂ := fun l => (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), x₀ b) /
      ((Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l)).card : ℂ)
    set z₀ : (Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3 → ℂ := Sum.elim pt₀ lam₀
    have hz : (fun a => eval z₀ (xP a)) = x₀ := by
      rw [eval_xP]
      have : z₀ ∘ Sum.inl = pt₀ := rfl
      rw [this, hpx₀]
      exact (eq_projE'_add x₀).symm
    have e1 : eval z₀ (aeval xP c₂) = eval x₀ c₂ := by rw [eval_aeval', hz]
    have e2 : eval z₀ (rename Sum.inl q) = eval pt₀ q := by rw [eval_rename]; rfl
    have := congrArg (eval z₀) h0
    rw [map_zero, show Q = aeval xP c₂ * rename Sum.inl q from rfl, map_mul, e1, e2] at this
    exact (mul_ne_zero hc₀ hq₀) this
  have hg : (rename (Sum.inl : Idx m₁ m₂ m₃ ⊕ Fin 3 → (Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3) P) = 0 := by
    refine MvPolynomial.funext fun z => ?_
    rw [map_zero]
    refine eval_eq_zero_of_generic hQ (fun z hz => ?_) z
    rw [eval_rename]
    have e1 : eval z (aeval xP c₂) = eval (fun a => eval z (xP a)) c₂ := eval_aeval' _ _ _
    have e2 : eval z (rename Sum.inl q) = eval (z ∘ Sum.inl) q := eval_rename _ _ _
    rw [show Q = aeval xP c₂ * rename Sum.inl q from rfl, map_mul, e1, e2] at hz
    exact hP (z ∘ Sum.inl) _ (hproj z).symm (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)
  exact (rename_injective _ Sum.inl_injective) (hg.trans (map_zero _).symm)

end S3.G16
