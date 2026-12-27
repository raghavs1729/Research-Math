import P.Circle.S5Statements

/-!
# S5/JacEval — `d_x f(T^Q, X(T))[Y]` at a `Q`-th root of unity on `u = 0`

focalroots.md l.60–62: at `t` with `t^Q = 1` and `u(X(t)) = 0`,
`J_X(Y)(t) = B(X(t)) · u(Y(t))` when `f(1, x) = u(x) B(x)`.
-/

open MvPolynomial

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `∂/∂x_a` commutes with setting `z = 1` -/
theorem pderiv_atOne (a : Idx m₁ m₂ m₃) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    pderiv a (atOne g) = atOne (pderiv (some a) g) := by
  classical
  have hA : ∀ p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ, atOne (p + q) = atOne p + atOne q :=
    fun p q => by simp [atOne]
  induction g using MvPolynomial.induction_on with
  | C c => simp [atOne]
  | add p q hp hq => rw [hA, map_add, map_add, hA, hp, hq]
  | mul_X p o hp =>
    have hX : pderiv a (atOne (X o : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) =
        atOne (pderiv (some a) (X o : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) := by
      cases o with
      | none => simp [atOne, pderiv_X, Pi.single_apply]
      | some b =>
        by_cases h : b = a
        · subst h; simp [atOne, pderiv_X]
        · have h' : (some b : ZX m₁ m₂ m₃) ≠ some a := fun e => h (Option.some_injective _ e)
          simp [atOne, pderiv_X, Pi.single_apply, h, h', Ne.symm h, Ne.symm h']
    have hm : ∀ p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ, atOne (p * q) = atOne p * atOne q :=
      fun p q => by simp [atOne]
    rw [hm, Derivation.leibniz, pderiv_mul, hA, hm, hm, hp, hX, smul_eq_mul, smul_eq_mul]
    ring

theorem eval_atOne (x : Idx m₁ m₂ m₃ → ℂ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    eval x (atOne g) = evalZX (1, x) g := by
  rw [atOne, evalZX, ← coe_aeval_eq_eval]
  change ((aeval x).comp (aeval fun o : ZX m₁ m₂ m₃ => o.elim 1 X)) g = _
  rw [comp_aeval]
  change eval _ g = _
  congr 2
  funext o
  cases o <;> simp

theorem eval_rootPoly (Q : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Xf : Idx m₁ m₂ m₃ → Polynomial ℂ)
    (t : ℂ) : (rootPoly Q g Xf).eval t = evalZX (t ^ Q, evalFamily Xf t) g := by
  rw [rootPoly, evalZX, ← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
  change eval _ g = _
  congr 2
  funext o
  cases o <;> simp [evalFamily]

theorem pderiv_uPoly (l : Fin 3) (a : Idx m₁ m₂ m₃) (ha : listOf a = l) :
    pderiv a (uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) = 1 := by
  classical
  simp only [uPoly, map_sum, pderiv_X, Pi.single_apply]
  rw [Finset.sum_ite_eq']
  simp [ha]

theorem eval_uPoly (l : Fin 3) (x : Idx m₁ m₂ m₃ → ℂ) :
    eval x (uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) =
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), x a := by
  simp [uPoly]

/-- **the Jacobian at a root of unity on `u = 0`** -/
theorem eval_jacPoly (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : atOne f = uPoly l * B)
    (Xf Y : Idx m₁ m₂ m₃ → Polynomial ℂ) (t : ℂ) (ht : t ^ Q = 1)
    (hu : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (Xf a).eval t = 0) :
    (jacPoly Q f l Xf Y).eval t =
      eval (evalFamily Xf t) B *
        ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (Y a).eval t := by
  rw [jacPoly, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have ha' : listOf a = l := (Finset.mem_filter.mp ha).2
  rw [Polynomial.eval_mul, eval_rootPoly, ht, ← eval_atOne, ← pderiv_atOne, hB,
    Derivation.leibniz, pderiv_uPoly l a ha', smul_eq_mul, smul_eq_mul, map_add, map_mul,
    map_mul, eval_uPoly]
  have : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), evalFamily Xf t a = 0 :=
    hu
  rw [this]
  simp

end Circle.S5
