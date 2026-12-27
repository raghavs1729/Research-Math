import P.QB.Q37Reduce

/-!
# QB/SumNe — (d) of `QuarterMarkedData` is generic

For generic full-digit coefficients of list `l`, the list sum `u_l(X(ζ))` is nonzero at every `Q`-th root
of unity `ζ` (as soon as list `l` has a digit): the product over the `Q`-th roots of unity of the linear forms
`ξ ↦ Σ_{(v,u)} ζ^u ξ_{v,u}` is a nonzero polynomial (`generic_sumNe`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- the linear form `ξ ↦ u_l(X(ζ))` -/
def sumForm (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (ζ : ℂ) : MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ :=
  ∑ p ∈ digIdx T Q l, C (ζ ^ p.2) * X (p.1, p.2)

lemma eval_sumForm (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (ζ : ℂ) (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) :
    eval ξ (sumForm T Q l ζ) = listSum l (evalArr T Q (fun a u => ξ (a, u)) ζ) := by
  simp only [sumForm, map_sum, map_mul, eval_C, eval_X, listSum, LinearMap.coe_mk, AddHom.coe_mk,
    evalArr, digIdx]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  ring

lemma sumForm_ne_zero (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) {ζ : ℂ} (hζ : ζ ≠ 0)
    {v : Idx m₁ m₂ m₃} (hv : listOf v = l) {u : ℤ} (hu : u ∈ fullDigits T Q v) :
    sumForm T Q l ζ ≠ 0 := by
  classical
  intro h0
  have h := congrArg (eval fun q => if q = (v, u) then (1 : ℂ) else 0) h0
  rw [eval_sumForm, map_zero] at h
  simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk, evalArr] at h
  rw [Finset.sum_eq_single v, Finset.sum_eq_single u] at h
  · simp only [ite_true, one_mul] at h
    exact zpow_ne_zero u hζ h
  · intro u' _ hu'
    simp [Prod.ext_iff, hu']
  · intro hu'; exact absurd hu hu'
  · intro v' _ hv'
    refine Finset.sum_eq_zero fun u' _ => ?_
    simp [Prod.ext_iff, hv']
  · intro hv'; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩) hv'

/-- **(d) is generic** -/
theorem generic_sumNe (T : Trio m₁ m₂ m₃) {Q : ℕ} (hQ : 0 < Q) (l : Fin 3)
    {v : Idx m₁ m₂ m₃} (hv : listOf v = l) {u : ℤ} (hu : u ∈ fullDigits T Q v) :
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      ∀ ζ : ℂ, ζ ^ Q = 1 → listSum l (evalArr T Q (fun a u => ξ (a, u)) ζ) ≠ 0 := by
  classical
  refine ⟨∏ ζ ∈ Polynomial.nthRootsFinset Q (1 : ℂ), sumForm T Q l ζ, ?_, fun ξ hξ ζ hζ => ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro ζ hζ
    have hζ1 : ζ ^ Q = 1 := (Polynomial.mem_nthRootsFinset hQ 1).1 hζ
    have hζ0 : ζ ≠ 0 := by
      rintro rfl; rw [zero_pow hQ.ne'] at hζ1; exact zero_ne_one hζ1
    exact sumForm_ne_zero T Q l hζ0 hv hu
  · rw [map_prod, Finset.prod_ne_zero_iff] at hξ
    rw [← eval_sumForm]
    exact hξ ζ ((Polynomial.mem_nthRootsFinset hQ 1).2 hζ)

end Circle.QB
