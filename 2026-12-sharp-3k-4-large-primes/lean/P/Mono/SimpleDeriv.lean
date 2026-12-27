import P.Mono.SimpleFamily

/-!
# Mono/SimpleDeriv — `F_W = f(T^Q, X_W(T))` at `t₀`: a double root, and `F_W''(t₀) ≠ 0`

`F_W(t₀) = f(t₀^Q, v) = 0`; `F_W'(t₀) = ∂_z f · Q t₀^{Q−1} + Σ_b ∂_b f · w_b = 0` by the choice of `w_a`;
`∂F_W''(t₀)/∂ξ_{a,lo a} = 2 t₀^{lo a} ∂_a f(t₀^Q, v) ≠ 0`.
-/

open Polynomial Finset

noncomputable section

namespace Circle.Mono

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

namespace SD

variable (D : SD m₁ m₂ m₃)

/-- the substitution `z ↦ T^Q`, `x ↦ X_W` -/
def H : ZX m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X] := fun o => Option.elim o (X ^ D.Q) D.XW

theorem FW_eq : D.FW = MvPolynomial.aeval D.H D.f := rfl

/-- `t₀` as a constant of `ℂ[ξ]` -/
abbrev tc : Rξ m₁ m₂ m₃ := MvPolynomial.C D.t₀

theorem eval_map_C (p : ℂ[X]) :
    (p.map (MvPolynomial.C : ℂ →+* Rξ m₁ m₂ m₃)).eval D.tc = MvPolynomial.C (p.eval D.t₀) := by
  rw [eval_map, eval₂_at_apply]

theorem eval_Tt : D.Tt.eval D.tc = 0 := by simp

theorem eval_deriv_Tt_sq_mul (G : (Rξ m₁ m₂ m₃)[X]) : (derivative (D.Tt ^ 2 * G)).eval D.tc = 0 := by
  simp [sq, derivative_mul]

theorem eval_deriv2_Tt_sq_mul (G : (Rξ m₁ m₂ m₃)[X]) :
    (derivative (derivative (D.Tt ^ 2 * G))).eval D.tc = 2 * G.eval D.tc := by
  simp [sq, derivative_mul]
  left; norm_num

theorem eval_herm0_map (hn : 1 ≤ D.n b) (ht : D.t₀ ≠ 0) :
    ((herm0 D.t₀ (D.n b)).map (MvPolynomial.C : ℂ →+* Rξ m₁ m₂ m₃)).eval D.tc = 1 ∧
    (derivative ((herm0 D.t₀ (D.n b)).map (MvPolynomial.C : ℂ →+* Rξ m₁ m₂ m₃))).eval D.tc = 0 := by
  rw [derivative_map, eval_map_C, eval_map_C, herm0_eval _ ht, herm0_deriv_eval _ ht hn]
  simp

theorem eval_herm1_map (ht : D.t₀ ≠ 0) :
    ((herm1 D.t₀ (D.n b)).map (MvPolynomial.C : ℂ →+* Rξ m₁ m₂ m₃)).eval D.tc = 0 ∧
    (derivative ((herm1 D.t₀ (D.n b)).map (MvPolynomial.C : ℂ →+* Rξ m₁ m₂ m₃))).eval D.tc = 1 := by
  rw [derivative_map, eval_map_C, eval_map_C, herm1_eval, herm1_deriv_eval _ ht]
  simp

variable {D}
variable (hD : D.Good)
include hD

theorem eval_H (o : ZX m₁ m₂ m₃) : (D.H o).eval D.tc = MvPolynomial.C (D.pt o) := by
  cases o with
  | none => simp [H, pt]
  | some b =>
    simp only [H, Option.elim, pt]
    by_cases hb : listOf b = D.l
    · rw [XW, A, if_pos hb, eval_add, eval_add, eval_mul, eval_mul, eval_mul, eval_C, eval_C,
        eval_map_C, eval_map_C, herm0_eval _ hD.ht, herm1_eval, eval_pow, eval_Tt]
      simp
    · rw [XW_off b hb, hD.hv b hb]; simp

theorem eval_aeval_H (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    (MvPolynomial.aeval D.H g).eval D.tc = MvPolynomial.C (MvPolynomial.eval D.pt g) := by
  rw [eval_aeval_mv]
  simp_rw [eval_H hD]
  exact aeval_C_eq_C_eval _ _

/-- the first derivatives `X_o'(t₀)` -/
def d1 (D : SD m₁ m₂ m₃) (o : ZX m₁ m₂ m₃) : Rξ m₁ m₂ m₃ :=
  Option.elim o (MvPolynomial.C ((D.Q : ℂ) * D.t₀ ^ (D.Q - 1)))
    (fun b => if listOf b = D.l then D.w b else 0)

theorem eval_deriv_H (o : ZX m₁ m₂ m₃) : (derivative (D.H o)).eval D.tc = d1 D o := by
  cases o with
  | none => simp [H, d1, derivative_X_pow]
  | some b =>
    simp only [H, Option.elim, d1]
    by_cases hb : listOf b = D.l
    · have hn : 1 ≤ D.n b := by have := (hD.hwin b hb).1; simp only [n]; omega
      obtain ⟨e0, e0'⟩ := eval_herm0_map (D := D) hn hD.ht
      obtain ⟨e1, e1'⟩ := eval_herm1_map (D := D) (b := b) hD.ht
      rw [if_pos hb, XW, A, if_pos hb, derivative_add, eval_add, eval_deriv_Tt_sq_mul]
      simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
        eval_C, e0, e0', e1, e1']
      ring
    · rw [if_neg hb, XW_off b hb]; simp

theorem FW_eval : D.FW.eval D.tc = 0 := by
  rw [FW_eq, eval_aeval_H hD, hD.hf0, map_zero]

theorem sum_w : ∑ b : Idx m₁ m₂ m₃, MvPolynomial.C (D.cf (some b)) *
      (if listOf b = D.l then D.w b else 0) =
    MvPolynomial.C (D.cf (some D.a)) * D.w D.a + ∑ b ∈ univ.filter (fun b => listOf b = D.l ∧ b ≠ D.a),
      MvPolynomial.C (D.cf (some b)) * MvPolynomial.X (b, D.hi b) := by
  rw [Finset.sum_filter]
  have : ∀ b : Idx m₁ m₂ m₃, MvPolynomial.C (D.cf (some b)) * (if listOf b = D.l then D.w b else 0) =
      (if D.a = b then MvPolynomial.C (D.cf (some D.a)) * D.w D.a else 0) +
      (if listOf b = D.l ∧ b ≠ D.a then MvPolynomial.C (D.cf (some b)) * MvPolynomial.X (b, D.hi b)
        else 0) := by
    intro b
    by_cases hb : b = D.a
    · subst hb; simp [hD.hla]
    · rw [if_neg (Ne.symm hb)]
      by_cases hl : listOf b = D.l
      · simp [hl, hb, w]
      · simp [hl]
  rw [Finset.sum_congr rfl fun b _ => this b, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem FW_deriv_eval : (derivative D.FW).eval D.tc = 0 := by
  rw [FW_eq, derivative_aeval_mv, eval_finsetSum]
  simp only [eval_mul, eval_aeval_H hD, eval_deriv_H hD]
  have hcf : ∀ o, MvPolynomial.eval D.pt (MvPolynomial.pderiv o D.f) = D.cf o := fun _ => rfl
  simp only [hcf]
  rw [Fintype.sum_option]
  simp only [d1, Option.elim]
  rw [sum_w hD, w, if_pos rfl, mul_sub, Finset.mul_sum, ← map_mul MvPolynomial.C (D.cf (some D.a)),
    mul_div_cancel₀ _ hD.hca]
  have : ∀ b ∈ univ.filter (fun b => listOf b = D.l ∧ b ≠ D.a),
      MvPolynomial.C (D.cf (some D.a)) * (MvPolynomial.C (D.cf (some b) / D.cf (some D.a)) *
        MvPolynomial.X (b, D.hi b)) = MvPolynomial.C (D.cf (some b)) * MvPolynomial.X (b, D.hi b) := by
    intro b _
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hD.hca]
  rw [Finset.sum_congr rfl this, map_neg, ← map_mul]
  ring_nf

/-- the variable `ξ_{a, lo a}` -/
abbrev ia (D : SD m₁ m₂ m₃) : Idx m₁ m₂ m₃ × ℤ := (D.a, D.lo D.a)

omit hD in
theorem pderiv_two : MvPolynomial.pderiv D.ia (2 : Rξ m₁ m₂ m₃) = 0 := by
  rw [← map_ofNat MvPolynomial.C 2, MvPolynomial.pderiv_C]

omit hD in
theorem pderiv_w (b : Idx m₁ m₂ m₃) : MvPolynomial.pderiv D.ia (D.w b) = 0 := by
  unfold w
  split_ifs with hb
  · rw [map_sub, MvPolynomial.pderiv_C, zero_sub, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun b' hb' => ?_
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne, mul_zero]
    intro h
    exact (mem_filter.mp hb').2.2 (Prod.mk.inj h).1
  · rw [MvPolynomial.pderiv_X_of_ne]
    intro h
    exact hb (Prod.mk.inj h).1

theorem pderiv_d1 (o : ZX m₁ m₂ m₃) : MvPolynomial.pderiv D.ia (d1 D o) = 0 := by
  cases o with
  | none => simp [d1]
  | some b =>
    simp only [d1, Option.elim]
    split_ifs
    · exact pderiv_w b
    · simp

theorem pderiv_eval_genX' (b : Idx m₁ m₂ m₃) :
    MvPolynomial.pderiv D.ia ((S5.genX D.lo' D.hi' b).eval D.tc) =
      if b = D.a then D.tc ^ (D.lo D.a).toNat else 0 := by
  rw [S5.genX, eval_finsetSum, map_sum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, Derivation.leibniz, MvPolynomial.pderiv_X,
    smul_eq_mul]
  have hpow : ∀ k : ℕ, MvPolynomial.pderiv D.ia (D.tc ^ k) = 0 := fun k => by
    rw [← map_pow, MvPolynomial.pderiv_C]
  simp only [hpow, mul_zero, zero_add]
  split_ifs with hb
  · subst hb
    have hm : D.lo D.a ∈ Icc (D.lo' D.a) (D.hi' D.a) := by
      rw [lo'_of _ hD.hla, hi'_of _ hD.hla, mem_Icc]
      have := hD.hwin D.a hD.hla
      omega
    rw [Finset.sum_eq_single (D.lo D.a)]
    · simp
    · intro u _ hu
      rw [Pi.single_apply, if_neg]
      · simp
      · intro h; exact hu (Prod.mk.inj h).2
    · intro h; exact absurd hm h
  · refine Finset.sum_eq_zero fun u _ => ?_
    rw [Pi.single_apply, if_neg]
    · simp
    · intro h; exact hb (Prod.mk.inj h).1

theorem pderiv_eval_deriv2_H (o : ZX m₁ m₂ m₃) :
    MvPolynomial.pderiv D.ia ((derivative (derivative (D.H o))).eval D.tc) =
      if o = some D.a then 2 * D.tc ^ (D.lo D.a).toNat else 0 := by
  cases o with
  | none =>
    have : (X ^ D.Q : (Rξ m₁ m₂ m₃)[X]) = (X ^ D.Q : ℂ[X]).map MvPolynomial.C := by simp
    simp only [H, Option.elim]
    rw [this, derivative_map, derivative_map, eval_map_C, MvPolynomial.pderiv_C]
    simp
  | some b =>
    simp only [H, Option.elim]
    by_cases hb : listOf b = D.l
    · rw [XW, A, if_pos hb, derivative_add, derivative_add, eval_add, eval_deriv2_Tt_sq_mul]
      simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
        eval_C, ← derivative_map, eval_map_C, map_add, Derivation.leibniz, smul_eq_mul,
        MvPolynomial.pderiv_C, mul_zero, pderiv_w, zero_add, pderiv_eval_genX' hD]
      by_cases hba : b = D.a
      · subst hba; simp [MvPolynomial.pderiv_C, pderiv_two]
      · simp [hba, MvPolynomial.pderiv_C, pderiv_two]
    · rw [XW_off b hb]
      have : some b ≠ some D.a := fun h => hb (by rw [Option.some_inj.mp h]; exact hD.hla)
      simp [this]

/-- `∂F_W''(t₀)/∂ξ_{a, lo a} = 2 t₀^{lo a} ∂_a f(t₀^Q, v)` -/
theorem pderiv_FW_deriv2 :
    MvPolynomial.pderiv D.ia ((derivative (derivative D.FW)).eval D.tc) =
      MvPolynomial.C (D.cf (some D.a)) * (2 * D.tc ^ (D.lo D.a).toNat) := by
  rw [FW_eq, derivative_aeval_mv, derivative_sum]
  simp only [derivative_mul, derivative_aeval_mv, eval_finsetSum, eval_add, eval_mul,
    eval_aeval_H hD, eval_deriv_H hD, map_sum, map_add, Derivation.leibniz, smul_eq_mul,
    MvPolynomial.pderiv_C, pderiv_d1 hD, mul_zero, zero_add, add_zero, Finset.sum_const_zero,
    pderiv_eval_deriv2_H hD]
  rw [Finset.sum_eq_single (some D.a)]
  · simp [cf]
  · intro o _ ho; simp [ho]
  · intro h; exact absurd (mem_univ _) h

theorem FW_deriv2_ne_zero : (derivative (derivative D.FW)).eval D.tc ≠ 0 := by
  intro h
  have := pderiv_FW_deriv2 hD
  rw [h, map_zero, eq_comm, mul_eq_zero, MvPolynomial.C_eq_zero] at this
  rcases this with h1 | h1
  · exact hD.hca h1
  · rw [← map_pow, ← map_ofNat MvPolynomial.C 2, ← map_mul, MvPolynomial.C_eq_zero] at h1
    exact mul_ne_zero two_ne_zero (pow_ne_zero _ hD.ht) h1

end SD

end Circle.Mono
