import P.Poly.PlaneAlgebra
import P.Poly.SuStep

/-!
# M12 Step 3: a nonzero invariant subalgebra of `su(P)` is all of `su(P)`

For an orthonormal basis `(v, w)` of the plane `P`: `R_v` fixes `X3`, sends `X1 ↦ X2 ↦ −X1`
(`conj_X1`, `conj_X2`, `conj_X3`); `[X1, X2] = 2 X3`. `suIn_of_generators`: `X1, X2, X3 ∈ L` gives
`SuIn L (span{v, w})`. `plane_generators`: a nonzero real subspace of `su(P)` closed under brackets and
under conjugation by `R_v` and `R_{v'}`, with `v'` having nonzero components on `v` and `w`, contains
`X1, X2, X3` (w3-mono.tex, Step 3: a one-dimensional subalgebra would be the common axis of the two
quarter turns).
-/

open Matrix

namespace CirclePlan.Poly

variable {b : ℕ}

section Basis

variable (v w : Fin b → ℂ) (hvv : star v ⬝ᵥ v = 1) (hww : star w ⬝ᵥ w = 1) (hvw : star v ⬝ᵥ w = 0)
  (hwv : star w ⬝ᵥ v = 0)

include hvv in
theorem reflQuarter_mulVec_self : reflQuarter v *ᵥ v = Complex.I • v := by
  rw [reflQuarter_mulVec, hvv, mul_one]; module

include hvw in
theorem reflQuarter_mulVec_orth : reflQuarter v *ᵥ w = w := by
  rw [reflQuarter_mulVec, hvw, mul_zero, zero_smul, add_zero]

include hvv hvw in
theorem conj_X1 : reflQuarter v * skw v w * star (reflQuarter v) = skw (Complex.I • v) w := by
  rw [skw_conj, reflQuarter_mulVec_self v hvv, reflQuarter_mulVec_orth v w hvw]

include hvv hvw in
theorem conj_X2 :
    reflQuarter v * skw (Complex.I • v) w * star (reflQuarter v) = -skw v w := by
  rw [skw_conj, mulVec_smul, reflQuarter_mulVec_self v hvv, reflQuarter_mulVec_orth v w hvw,
    smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [skw, star_neg, vecMulVec_neg, neg_vecMulVec]
  abel

include hvv hvw in
theorem conj_X3 : reflQuarter v * x3 v w * star (reflQuarter v) = x3 v w := by
  rw [x3, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, conj_vecMulVec, conj_vecMulVec,
    reflQuarter_mulVec_self v hvv, reflQuarter_mulVec_orth v w hvw, star_smul, smul_vecMulVec,
    vecMulVec_smul, smul_smul, Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul]

include hvv hww hvw hwv in
theorem bracket_X1_X2 :
    skw v w * skw (Complex.I • v) w - skw (Complex.I • v) w * skw v w = (2 : ℝ) • x3 v w := by
  rw [skw_I_smul]
  simp only [skw, x3, sub_mul, mul_sub, add_mul, mul_add, mul_smul_comm, smul_mul_assoc,
    vecMulVec_mul_vecMulVec, hvv, hww, hvw, hwv, zero_smul, one_smul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  module

theorem star_prPlane : star (prPlane v w) = prPlane v w := by
  rw [prPlane, star_add, star_vecMulVec_star, star_vecMulVec_star]

include hvv hww hvw hwv in
theorem prPlane_mulVec_of_mem {x : Fin b → ℂ} (hx : x ∈ Submodule.span ℂ {v, w}) :
    prPlane v w *ᵥ x = x := by
  refine Submodule.span_induction (p := fun x _ => prPlane v w *ᵥ x = x) ?_ ?_ ?_ ?_ hx
  · rintro y (rfl | rfl)
    · simp [prPlane, add_mulVec, vecMulVec_mulVec, hvv, hwv]
    · simp [prPlane, add_mulVec, vecMulVec_mulVec, hvw, hww]
  · simp
  · intro x y _ _ hx hy; rw [mulVec_add, hx, hy]
  · intro a x _ hx; rw [mulVec_smul, hx]

theorem skw_conjTranspose (x e : Fin b → ℂ) : (skw x e)ᴴ = -skw x e := by
  ext i j
  simp [skw, vecMulVec_apply, mul_comm]

theorem trace_skw (x e : Fin b → ℂ) (h : star e ⬝ᵥ x = 0) : (skw x e).trace = 0 := by
  rw [skw, trace_sub, trace_vecMulVec, trace_vecMulVec, dotProduct_comm x, dotProduct_comm e, h,
    orth_symm h, sub_self]

include hvv hww hvw hwv in
/-- `X1, X2, X3 ∈ L` give `su(span{v, w}) ⊆ L` -/
theorem suIn_of_generators (L : Submodule ℝ (Matrix (Fin b) (Fin b) ℂ)) (h1 : skw v w ∈ L)
    (h2 : skw (Complex.I • v) w ∈ L) (h3 : x3 v w ∈ L) : SuIn L (Submodule.span ℂ {v, w}) := by
  intro x hx e he hxe
  have hY : prPlane v w * skw x e * prPlane v w = skw x e := by
    nth_rewrite 2 [← star_prPlane v w]
    rw [skw_conj, prPlane_mulVec_of_mem v w hvv hww hvw hwv hx,
      prPlane_mulVec_of_mem v w hvv hww hvw hwv he]
  obtain ⟨a, c, d, hacd⟩ := planeExpand v w _ hvv hww hvw hwv hY (skw_conjTranspose x e)
    (trace_skw x e hxe)
  rw [hacd]
  exact L.add_mem (L.add_mem (L.smul_mem _ h1) (L.smul_mem _ h2)) (L.smul_mem _ h3)

end Basis

section Gen

variable (L : Submodule ℝ (Matrix (Fin b) (Fin b) ℂ))
  (hbr : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)

include hbr in
/-- case of a nonzero rotating part -/
theorem generators_of_rot (v w : Fin b → ℂ) (hvv : star v ⬝ᵥ v = 1) (hww : star w ⬝ᵥ w = 1)
    (hvw : star v ⬝ᵥ w = 0) (hwv : star w ⬝ᵥ v = 0)
    (hAd : ∀ Y ∈ L, reflQuarter v * Y * star (reflQuarter v) ∈ L) (a c : ℝ) (hac : ¬ (a = 0 ∧ c = 0))
    (hZ : a • skw v w + c • skw (Complex.I • v) w ∈ L) :
    skw v w ∈ L ∧ skw (Complex.I • v) w ∈ L ∧ x3 v w ∈ L := by
  have hAdZ : a • skw (Complex.I • v) w - c • skw v w ∈ L := by
    have := hAd _ hZ
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      conj_X1 v w hvv hvw, conj_X2 v w hvv hvw, smul_neg, ← sub_eq_add_neg] at this
    exact this
  have hn : a ^ 2 + c ^ 2 ≠ 0 := by
    intro h
    apply hac
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg c]
  have e1 : a / (a ^ 2 + c ^ 2) * a + c / (a ^ 2 + c ^ 2) * c = 1 := by field_simp
  have h1 : skw v w ∈ L := by
    have := L.sub_mem (L.smul_mem (a / (a ^ 2 + c ^ 2)) hZ) (L.smul_mem (c / (a ^ 2 + c ^ 2)) hAdZ)
    convert this using 1
    linear_combination (norm := module) -(e1 • skw v w)
  have h2 : skw (Complex.I • v) w ∈ L := by
    have := L.add_mem (L.smul_mem (c / (a ^ 2 + c ^ 2)) hZ) (L.smul_mem (a / (a ^ 2 + c ^ 2)) hAdZ)
    convert this using 1
    linear_combination (norm := module) -(e1 • skw (Complex.I • v) w)
  refine ⟨h1, h2, ?_⟩
  have := L.smul_mem (1 / 2 : ℝ) (hbr _ h1 _ h2)
  rw [bracket_X1_X2 v w hvv hww hvw hwv, smul_smul] at this
  simpa using this

omit hbr in
/-- the rotating part of an element: `Y − Ad(R_v)² Y` -/
theorem rot_part_mem (v w : Fin b → ℂ) (hvv : star v ⬝ᵥ v = 1) (hvw : star v ⬝ᵥ w = 0)
    (hAd : ∀ Y ∈ L, reflQuarter v * Y * star (reflQuarter v) ∈ L) (a c d : ℝ) {Y : Matrix (Fin b) (Fin b) ℂ}
    (hY : Y ∈ L) (hexp : Y = a • skw v w + c • skw (Complex.I • v) w + d • x3 v w) :
    (2 * a) • skw v w + (2 * c) • skw (Complex.I • v) w ∈ L := by
  have hA1 := hAd _ hY
  have hA2 := hAd _ hA1
  have hconj : ∀ M : Matrix (Fin b) (Fin b) ℂ, ∀ r : ℝ,
      reflQuarter v * (r • M) * star (reflQuarter v) = r • (reflQuarter v * M * star (reflQuarter v)) :=
    fun M r => by rw [mul_smul_comm, smul_mul_assoc]
  have h := L.sub_mem hY hA2
  convert h using 1
  rw [hexp]
  simp only [mul_add, add_mul, hconj, conj_X1 v w hvv hvw, conj_X2 v w hvv hvw, conj_X3 v w hvv hvw,
    smul_neg, mul_neg, neg_mul]
  module

include hbr in
/-- **Step 3, algebraic part**: a nonzero subspace of `su(P)` closed under brackets and under
conjugation by `R_v`, `R_{v'}` contains the generators of `su(P)`. -/
theorem plane_generators (v w v' w' : Fin b → ℂ) (hvv : star v ⬝ᵥ v = 1) (hww : star w ⬝ᵥ w = 1)
    (hvw : star v ⬝ᵥ w = 0) (hwv : star w ⬝ᵥ v = 0) (hv'v' : star v' ⬝ᵥ v' = 1)
    (hw'w' : star w' ⬝ᵥ w' = 1) (hv'w' : star v' ⬝ᵥ w' = 0) (hw'v' : star w' ⬝ᵥ v' = 0)
    (hPr : prPlane v' w' = prPlane v w)
    (hLsu : ∀ Y ∈ L, prPlane v w * Y * prPlane v w = Y ∧ Yᴴ = -Y ∧ Y.trace = 0)
    (hAd : ∀ Y ∈ L, reflQuarter v * Y * star (reflQuarter v) ∈ L)
    (hAd' : ∀ Y ∈ L, reflQuarter v' * Y * star (reflQuarter v') ∈ L)
    (hv' : v' = (star v ⬝ᵥ v') • v + (star w ⬝ᵥ v') • w)
    (hα : star v ⬝ᵥ v' ≠ 0) (hβ : star w ⬝ᵥ v' ≠ 0) {Y : Matrix (Fin b) (Fin b) ℂ} (hY : Y ∈ L)
    (hY0 : Y ≠ 0) : skw v w ∈ L ∧ skw (Complex.I • v) w ∈ L ∧ x3 v w ∈ L := by
  obtain ⟨hYP, hYs, hYt⟩ := hLsu Y hY
  obtain ⟨a, c, d, hexp⟩ := planeExpand v w Y hvv hww hvw hwv hYP hYs hYt
  by_cases hac : a = 0 ∧ c = 0
  swap
  · refine generators_of_rot L hbr v w hvv hww hvw hwv hAd a c hac ?_
    have := L.smul_mem (1 / 2 : ℝ) (rot_part_mem L v w hvv hvw hAd a c d hY hexp)
    convert this using 1
    rw [smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  obtain ⟨rfl, rfl⟩ := hac
  have hYP' : prPlane v' w' * Y * prPlane v' w' = Y := by rw [hPr]; exact hYP
  obtain ⟨a', c', d', hexp'⟩ := planeExpand v' w' Y hv'v' hw'w' hv'w' hw'v' hYP' hYs hYt
  by_cases hac' : a' = 0 ∧ c' = 0
  swap
  · obtain ⟨g1, g2, g3⟩ := generators_of_rot L hbr v' w' hv'v' hw'w' hv'w' hw'v' hAd' a' c' hac' (by
      have := L.smul_mem (1 / 2 : ℝ) (rot_part_mem L v' w' hv'v' hv'w' hAd' a' c' d' hY hexp')
      convert this using 1
      rw [smul_add, smul_smul, smul_smul]
      congr 2 <;> ring)
    have hsu := suIn_of_generators v' w' hv'v' hw'w' hv'w' hw'v' L g1 g2 g3
    have hmem : ∀ x : Fin b → ℂ, x ∈ Submodule.span ℂ {v, w} → x ∈ Submodule.span ℂ {v', w'} := by
      intro x hx
      rw [← prPlane_mulVec_of_mem v w hvv hww hvw hwv hx, ← hPr]
      simp only [prPlane, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hv : v ∈ Submodule.span ℂ {v', w'} := hmem v (Submodule.subset_span (by simp))
    have hw : w ∈ Submodule.span ℂ {v', w'} := hmem w (Submodule.subset_span (by simp))
    have k1 : skw v w ∈ L := hsu v hv w hw hwv
    have k2 : skw (Complex.I • v) w ∈ L :=
      hsu _ (Submodule.smul_mem _ _ hv) w hw (by rw [dotProduct_smul, hwv, smul_zero])
    refine ⟨k1, k2, ?_⟩
    have := L.smul_mem (1 / 2 : ℝ) (hbr _ k1 _ k2)
    rw [bracket_X1_X2 v w hvv hww hvw hwv, smul_smul] at this
    simpa using this
  obtain ⟨rfl, rfl⟩ := hac'
  exfalso
  apply hY0
  have hY1 : Y = (d : ℂ) • x3 v w := by
    rw [hexp, zero_smul, zero_smul, zero_add, zero_add, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  have hY2 : Y = (d' : ℂ) • x3 v' w' := by
    rw [hexp', zero_smul, zero_smul, zero_add, zero_add, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  have hx3 : ∀ x y z : Fin b → ℂ,
      x3 x y *ᵥ z = Complex.I • ((star x ⬝ᵥ z) • x - (star y ⬝ᵥ z) • y) := by
    intro x y z
    simp only [x3, smul_mulVec, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  have key := congrArg (fun M => M *ᵥ v') (hY1.symm.trans hY2)
  simp only [smul_mulVec, hx3, hv'v', hw'v', one_smul, zero_smul, sub_zero] at key
  have kv := congrArg (fun x => star v ⬝ᵥ x) key
  have kw := congrArg (fun x => star w ⬝ᵥ x) key
  conv_rhs at kv => rw [hv']
  conv_rhs at kw => rw [hv']
  simp only [dotProduct_smul, dotProduct_sub, dotProduct_add, hvv, hvw, hwv, hww, smul_eq_mul,
    mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add] at kv kw
  have hd : (d : ℂ) = d' := by
    have : ((d : ℂ) - d') * (Complex.I * (star v ⬝ᵥ v')) = 0 := by linear_combination kv
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (mul_ne_zero Complex.I_ne_zero hα)
  have hd0 : (d : ℂ) = 0 := by
    have : ((d : ℂ) + d') * (Complex.I * (star w ⬝ᵥ v')) = 0 := by linear_combination -kw
    rcases mul_eq_zero.mp this with h | h
    · rw [← hd] at h; linear_combination h / 2
    · exact absurd h (mul_ne_zero Complex.I_ne_zero hβ)
  rw [hY1, hd0, zero_smul]

end Gen

end CirclePlan.Poly
