import P.QC.QIntDegDefs2
import P.QC.QIntLocal
import P.QC.QIntNoSmall
import P.QC.QIntCases

/-!
# QC/QIntDegCore — the core inequality of `lem:w3-degU` (`Circle.QInt.DegCore`)

Write `(w^U; y) = R · w^H` and `δ = det Λ_i(y_j)`. At a valuation `v` of `FT̄` trivial on `ℂ(P)`, with `x = v(T)`,
`LocalCmp` in the frame `T^N` (`N = B`, `0`, `E` for `x < 1`, `x = 1`, `x > 1`) gives
`v(δ) x^{a_U} ≤ v(det R) x^{a_H}`, `v(δ) ≤ v(det R)`, `v(δ) x^{-b_U} ≤ v(det R) x^{-b_H}` (`local_scaled`,
`case_bounds`). If `a_U + b_U < a_H + b_H` then `ε = δ / det R · T^{a_U - a_H}` contradicts `NoSmall` (`eps_bound`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QInt

open QC2

/-! ## the value group -/

section Gam

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem gam_aux {a b D y : Γ} (hD : D ≠ 0) (hy : y ≠ 0) (h : a * b ≤ D * y) :
    a * D⁻¹ * (b * y⁻¹) ≤ 1 := by
  calc a * D⁻¹ * (b * y⁻¹) = (a * b) * (D⁻¹ * y⁻¹) := by ac_rfl
    _ ≤ (D * y) * (D⁻¹ * y⁻¹) := mul_le_mul' h le_rfl
    _ = 1 := by rw [mul_mul_mul_comm, mul_inv_cancel₀ hD, mul_inv_cancel₀ hy, mul_one]

theorem zp_mono_lt {x : Γ} (hx : x < 1) (hx0 : x ≠ 0) {a b : ℤ} (h : a ≤ b) : x ^ b ≤ x ^ a := by
  have e : x ^ b = x ^ a * x ^ (b - a) := by rw [← zpow_add₀ hx0]; congr 1; ring
  rw [e]
  calc x ^ a * x ^ (b - a) ≤ x ^ a * 1 := mul_le_mul' le_rfl (zp_le hx.le (by omega))
    _ = _ := mul_one _

theorem zp_mono_gt {x : Γ} (hx : 1 < x) {a b : ℤ} (h : a ≤ b) : x ^ a ≤ x ^ b := by
  have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
  have e : x ^ a = x ^ b * x ^ (a - b) := by rw [← zpow_add₀ hx0]; congr 1; ring
  rw [e]
  calc x ^ b * x ^ (a - b) ≤ x ^ b * 1 := mul_le_mul' le_rfl (zp_le' hx.le (by omega))
    _ = _ := mul_one _

/-- the final estimate of `ε = δ / det R · T^{a_U - a_H}` -/
theorem eps_bound {x a D : Γ} (hx0 : x ≠ 0) (hD : D ≠ 0) (aU bU aH bH : ℤ) (h : aU + bU < aH + bH)
    (h1 : x < 1 → a * x ^ aU ≤ D * x ^ aH) (h2 : x = 1 → a ≤ D)
    (h3 : 1 < x → a * x ^ (-bU) ≤ D * x ^ (-bH)) :
    a * D⁻¹ * x ^ (-(aH - aU)) ≤ 1 ∧ (1 < x → a * D⁻¹ * x ^ (-(aH - aU)) < 1) := by
  have hz : ∀ k : ℤ, x ^ k ≠ 0 := fun k => zpow_ne_zero k hx0
  have big : 1 < x → a * D⁻¹ * x ^ (-(aH - aU)) < 1 := by
    intro hx
    have e : a * D⁻¹ * x ^ (-(aH - aU)) =
        (a * D⁻¹ * (x ^ (-bU) * (x ^ (-bH))⁻¹)) * x ^ ((aU + bU) - (aH + bH)) := by
      rw [← zpow_neg, mul_assoc (a * D⁻¹), ← zpow_add₀ hx0, ← zpow_add₀ hx0]; congr 2; ring
    rw [e]
    exact mul_lt_of_le_one_of_lt (gam_aux hD (hz _) (h3 hx)) (zp_lt' hx (by omega))
  refine ⟨?_, big⟩
  rcases lt_trichotomy x 1 with hx | hx | hx
  · have e : a * D⁻¹ * x ^ (-(aH - aU)) = a * D⁻¹ * (x ^ aU * (x ^ aH)⁻¹) := by
      rw [← zpow_neg, ← zpow_add₀ hx0]; congr 2; ring
    rw [e]; exact gam_aux hD (hz _) (h1 hx)
  · have h4 : a * 1 ≤ D * 1 := by rw [mul_one, mul_one]; exact h2 hx
    have := gam_aux hD one_ne_zero h4
    rw [hx, one_zpow]
    rw [inv_one, mul_one] at this
    exact this
  · exact (big hx).le

end Gam

/-! ## valuations of Laurent polynomials -/

section Val

variable {m₁ m₂ m₃ : ℕ} {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation (FT m₁ m₂ m₃) Γ)

theorem w_tF (k : ℤ) : w (tF k) = w (tF 1) ^ k := by rw [← tF_zpow, map_zpow₀]

theorem val_lo (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) (hx : w (tF 1) < 1)
    {f : LaurentPolynomial (Fp m₁ m₂ m₃)} (hf : f ≠ 0) :
    w (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f) = w (tF 1) ^ ordZero f := by
  obtain ⟨g, hg⟩ : ∃ g : LaurentPolynomial (Fp m₁ m₂ m₃), g = f * LaurentPolynomial.T (-QC.lo f) := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := by rw [hg]; exact QC.mul_T_ne_zero hf _
  have hlo : QC.lo g = 0 := by rw [hg, QC.lo_mul_T hf, add_neg_cancel]
  have hs := QC.support_nonempty hg0
  have h0 : (0 : ℤ) ∈ g.coeff.support := by
    have := Finset.min'_mem _ hs
    have e : QC.lo g = g.coeff.support.min' hs := by rw [QC.lo, dif_pos hs]
    rwa [← e, hlo] at this
  have h1 : w (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) g) = 1 := by
    refine val_alg_unit w hw g h0 fun k hk hk0 => ?_
    have := QBun.Lo_of_lo g k hk
    rw [hlo] at this
    rw [w_tF]; exact zp_lt hx (lt_of_le_of_ne this (Ne.symm hk0))
  have e : f = g * LaurentPolynomial.T (QC.lo f) := by
    rw [hg, mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
  have e2 : algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f =
      algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) g * tF (QC.lo f) := by
    rw [tF, ← map_mul, ← e]
  rw [e2, map_mul, h1, one_mul, w_tF]; rfl

theorem val_hi (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) (hx : 1 < w (tF 1))
    {f : LaurentPolynomial (Fp m₁ m₂ m₃)} (hf : f ≠ 0) :
    w (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f) = w (tF 1) ^ degTop f := by
  obtain ⟨g, hg⟩ : ∃ g : LaurentPolynomial (Fp m₁ m₂ m₃), g = f * LaurentPolynomial.T (-QC.hi f) := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := by rw [hg]; exact QC.mul_T_ne_zero hf _
  have hhi : QC.hi g = 0 := by rw [hg, QC.hi_mul_T hf, add_neg_cancel]
  have hs := QC.support_nonempty hg0
  have h0 : (0 : ℤ) ∈ g.coeff.support := by
    have := Finset.max'_mem _ hs
    have e : QC.hi g = g.coeff.support.max' hs := by rw [QC.hi, dif_pos hs]
    rwa [← e, hhi] at this
  have h1 : w (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) g) = 1 := by
    refine val_alg_unit w hw g h0 fun k hk hk0 => ?_
    have := QBun.Hi_of_hi g k hk
    rw [hhi] at this
    rw [w_tF]; exact zp_lt' hx (lt_of_le_of_ne this hk0)
  have e : f = g * LaurentPolynomial.T (QC.hi f) := by
    rw [hg, mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
  have e2 : algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f =
      algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) g * tF (QC.hi f) := by
    rw [tF, ← map_mul, ← e]
  rw [e2, map_mul, h1, one_mul, w_tF]; rfl

theorem val_one (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) (hx : w (tF 1) = 1)
    (f : LaurentPolynomial (Fp m₁ m₂ m₃)) :
    w (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f) ≤ 1 :=
  val_alg_le w hw f fun k _ => by rw [w_tF, hx, one_zpow]

end Val

/-! ## scaled minors -/

section Minor

variable {m₁ m₂ m₃ : ℕ}

theorem tF_prod {ι : Type} (s : Finset ι) (n : ι → ℤ) :
    ∏ k ∈ s, (tF (n k) : FT m₁ m₂ m₃) = tF (∑ k ∈ s, n k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tF_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, tF_mul]

theorem tF_cancel (k : ℤ) (z : FT m₁ m₂ m₃) : tF k * (tF (-k) * z) = z := by
  rw [← mul_assoc, tF_mul, add_neg_cancel, tF_zero, one_mul]

theorem scaled_det {r : ℕ} (w : Fin r → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃))
    (N : Idx m₁ m₂ m₃ → ℤ) (g : Fin r → Idx m₁ m₂ m₃) :
    (Matrix.of fun j k => tF (-N (g k)) *
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (w j (g k))).det =
      tF (-∑ k, N (g k)) * algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
        ((Matrix.of w).submatrix id g).det := by
  have h := Matrix.det_mul_row (fun k => (tF (-N (g k)) : FT m₁ m₂ m₃))
    ((algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)).mapMatrix ((Matrix.of w).submatrix id g))
  rw [tF_prod, Finset.sum_neg_distrib, ← RingHom.map_det] at h
  exact h

theorem sum_enum {r : ℕ} (I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r}) (N : Idx m₁ m₂ m₃ → ℤ) :
    ∑ k : Fin r, N (I.1.equivFin.symm (k.cast I.2.symm)) = ∑ a ∈ I.1, N a := by
  rw [← Finset.sum_coe_sort I.1 N]
  exact Fintype.sum_equiv ((finCongr I.2.symm).trans I.1.equivFin.symm) _ _ fun k => rfl

theorem scaled_plucker {r : ℕ} (w : Fin r → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃))
    (N : Idx m₁ m₂ m₃ → ℤ) (I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r}) :
    (Matrix.of fun j k : Fin r => tF (-N (I.1.equivFin.symm (k.cast I.2.symm))) *
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
          (w j (I.1.equivFin.symm (k.cast I.2.symm)))).det =
      tF (-∑ a ∈ I.1, N a) * algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker w I) := by
  have h := scaled_det w N (fun k : Fin r => (I.1.equivFin.symm (k.cast I.2.symm) : Idx m₁ m₂ m₃))
  rw [sum_enum] at h
  exact h

theorem minor_le {r : ℕ} (w : Fin r → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃))
    (N : Idx m₁ m₂ m₃ → ℤ) {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ) (MH : Γ)
    (h : ∀ J, plucker w J ≠ 0 → v (algebraMap (FT m₁ m₂ m₃) _ (tF (-∑ a ∈ J.1, N a) *
      algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker w J))) ≤ MH)
    (g : Fin r → Idx m₁ m₂ m₃) :
    v (algebraMap (FT m₁ m₂ m₃) _ (Matrix.of fun j k => tF (-N (g k)) *
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (w j (g k))).det) ≤ MH := by
  rw [scaled_det]
  rcases QBun.minor_plucker w g with h0 | ⟨J, hsum, hpm⟩
  · rw [h0]; simp
  · have hpl : QBun.minorI w J = plucker w J := rfl
    rw [hpl] at hpm
    by_cases hJ : plucker w J = 0
    · rcases hpm with e | e <;> rw [e, hJ] <;> simp
    · have h1 := h J hJ
      rw [hsum N]
      rcases hpm with e | e
      · rw [e]; exact h1
      · rw [e, map_neg, mul_neg, map_neg, Valuation.map_neg]; exact h1

end Minor

/-! ## the local bound in a scaled frame -/

section Local

variable {m₁ m₂ m₃ : ℕ}

/-- the diagonal scaling `h ↦ T^N h` -/
def scl (N : Idx m₁ m₂ m₃ → ℤ) :
    (Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) →ₗ[FT m₁ m₂ m₃] (Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) where
  toFun h := fun a => tF (N a) * h a
  map_add' h h' := by funext a; simp [mul_add]
  map_smul' c h := by funext a; simp [mul_left_comm]

theorem local_scaled (B E : Idx m₁ m₂ m₃ → ℤ) (r c : ℕ)
    (wU : Fin r → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃))
    (y : Fin c → Idx m₁ m₂ m₃ → FT m₁ m₂ m₃)
    (wH : Fin (r + c) → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃))
    (R : Matrix (Fin (r + c)) (Fin (r + c)) (FT m₁ m₂ m₃))
    (hR : ∀ j, Fin.append
        (fun j a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a)) y j =
      ∑ k, R j k • (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH k a)))
    (Lam : Fin c → (Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) →ₗ[FT m₁ m₂ m₃] AlgebraicClosure (FT m₁ m₂ m₃))
    (hLam : ∀ i j, Lam i (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a)) = 0)
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ)
    (hint : ∀ h ∈ Submodule.span (FT m₁ m₂ m₃)
        (Set.range fun j a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH j a)),
      (∀ α, v (algebraMap (FT m₁ m₂ m₃) _ (h α)) ≤
        max (v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ B α) (v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ E α)) →
      ∀ i, v (Lam i h) ≤ 1)
    (N : Idx m₁ m₂ m₃ → ℤ)
    (hN : ∀ α, v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ N α ≤
      max (v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ B α) (v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ E α))
    (MH : Γ)
    (hMH : ∀ J, plucker wH J ≠ 0 → v (algebraMap (FT m₁ m₂ m₃) _ (tF (-∑ a ∈ J.1, N a) *
      algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker wH J))) ≤ MH)
    (I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r}) :
    v (Matrix.of fun i j => Lam i (y j)).det * v (algebraMap (FT m₁ m₂ m₃) _ (tF (-∑ a ∈ I.1, N a) *
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker wU I))) ≤
      v (algebraMap (FT m₁ m₂ m₃) _ R.det) * MH := by
  classical
  have h1 : ∀ j, Fin.append
      (fun j a => tF (-N a) * algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a))
      (fun j a => tF (-N a) * y j a) j =
      ∑ k, R j k • (fun a => tF (-N a) *
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH k a)) := by
    intro j
    have hA : Fin.append
        (fun j a => tF (-N a) * algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a))
        (fun j a => tF (-N a) * y j a) j =
        fun a => tF (-N a) * Fin.append
          (fun j a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a)) y j a := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left, Fin.append_left]
      · rw [Fin.append_right, Fin.append_right]
    rw [hA, hR j]
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  have h2 : ∀ i j, ((Lam i).comp (scl N))
      (fun a => tF (-N a) * algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a)) = 0 := by
    intro i j
    have e : scl N (fun a => tF (-N a) *
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a)) =
        fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a) :=
      funext fun a => tF_cancel _ _
    rw [LinearMap.comp_apply, e]
    exact hLam i j
  have hvt : ∀ k : ℤ, v (algebraMap (FT m₁ m₂ m₃) _ (tF k)) = v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ k :=
    fun k => by rw [← tF_zpow, map_zpow₀, map_zpow₀]; rfl
  have h3 : ∀ h ∈ Submodule.span (FT m₁ m₂ m₃) (Set.range fun (j : Fin (r + c)) (a : Idx m₁ m₂ m₃) =>
      tF (-N a) * algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH j a)),
      (∀ α, v (algebraMap (FT m₁ m₂ m₃) _ (h α)) ≤ 1) → ∀ i, v (((Lam i).comp (scl N)) h) ≤ 1 := by
    intro h hh hle i
    rw [LinearMap.comp_apply]
    refine hint (scl N h) ?_ (fun α => ?_) i
    · have hsub : Submodule.span (FT m₁ m₂ m₃) (Set.range fun (j : Fin (r + c)) (a : Idx m₁ m₂ m₃) =>
          tF (-N a) * algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH j a)) ≤
          (Submodule.span (FT m₁ m₂ m₃) (Set.range fun (j : Fin (r + c)) (a : Idx m₁ m₂ m₃) =>
            algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH j a))).comap (scl N) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨k, rfl⟩
        have e : scl N (fun a => tF (-N a) *
            algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH k a)) =
            fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH k a) :=
          funext fun a => tF_cancel _ _
        have hk : (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH k a)) ∈
            Submodule.span (FT m₁ m₂ m₃) (Set.range fun (j : Fin (r + c)) (a : Idx m₁ m₂ m₃) =>
              algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH j a)) :=
          Submodule.subset_span ⟨k, rfl⟩
        rw [← e] at hk
        exact Submodule.mem_comap.2 hk
      exact hsub hh
    · show v (algebraMap (FT m₁ m₂ m₃) _ (tF (N α) * h α)) ≤ _
      rw [map_mul, map_mul, hvt]
      calc v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ N α * v (algebraMap (FT m₁ m₂ m₃) _ (h α))
          ≤ v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ N α * 1 := mul_le_mul' le_rfl (hle α)
        _ = v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ N α := mul_one _
        _ ≤ _ := hN α
  have key := localCmp v r c _ _ _ R h1 _ h2 h3 MH (fun g => minor_le wH N v MH hMH g)
    (fun k : Fin r => (I.1.equivFin.symm (k.cast I.2.symm) : Idx m₁ m₂ m₃))
  have e1 : (Matrix.of fun i j => ((Lam i).comp (scl N)) (fun a => tF (-N a) * y j a)) =
      Matrix.of fun i j => Lam i (y j) := by
    ext i j
    simp only [Matrix.of_apply, LinearMap.comp_apply]
    congr 1
    exact funext fun a => tF_cancel _ _
  rw [e1] at key
  rw [← scaled_plucker wU N I]
  exact key

end Local

/-! ## the three kinds of places -/

theorem case_bounds {m₁ m₂ m₃ : ℕ} (B E : Idx m₁ m₂ m₃ → ℤ) {r s : ℕ}
    (wU : Fin r → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃))
    (wH : Fin s → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃))
    (δ : AlgebraicClosure (FT m₁ m₂ m₃)) (d : FT m₁ m₂ m₃)
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ)
    (hv : ∀ k : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _ (cF k)) ≤ 1)
    (key : ∀ N : Idx m₁ m₂ m₃ → ℤ, (∀ α, v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ N α ≤
        max (v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ B α) (v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ E α)) →
      ∀ MH : Γ, (∀ J, plucker wH J ≠ 0 → v (algebraMap (FT m₁ m₂ m₃) _ (tF (-∑ a ∈ J.1, N a) *
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker wH J))) ≤ MH) →
      ∀ I, v δ * v (algebraMap (FT m₁ m₂ m₃) _ (tF (-∑ a ∈ I.1, N a) *
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker wU I))) ≤
        v (algebraMap (FT m₁ m₂ m₃) _ d) * MH)
    (hbez : ∃ lam : {I : Finset (Idx m₁ m₂ m₃) // I.card = r} → LaurentPolynomial (Fp m₁ m₂ m₃),
      ∑ I, lam I * plucker wU I = 1)
    (aH bH : ℤ) (haH : ∀ J, plucker wH J ≠ 0 → aH ≤ ordZero (plucker wH J) - ∑ a ∈ J.1, B a)
    (hbH : ∀ J, plucker wH J ≠ 0 → bH ≤ ∑ a ∈ J.1, E a - degTop (plucker wH J))
    (I I' : {I : Finset (Idx m₁ m₂ m₃) // I.card = r}) (hI : plucker wU I ≠ 0) (hI' : plucker wU I' ≠ 0) :
    (v (algebraMap (FT m₁ m₂ m₃) _ TF) < 1 →
      v δ * v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ (ordZero (plucker wU I) - ∑ a ∈ I.1, B a) ≤
        v (algebraMap (FT m₁ m₂ m₃) _ d) * v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ aH) ∧
    (v (algebraMap (FT m₁ m₂ m₃) _ TF) = 1 → v δ ≤ v (algebraMap (FT m₁ m₂ m₃) _ d)) ∧
    (1 < v (algebraMap (FT m₁ m₂ m₃) _ TF) →
      v δ * v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ (-(∑ a ∈ I'.1, E a - degTop (plucker wU I'))) ≤
        v (algebraMap (FT m₁ m₂ m₃) _ d) * v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ (-bH)) := by
  classical
  have hx0 : v (algebraMap (FT m₁ m₂ m₃) _ TF) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (tF_ne_zero 1))
  have hvt : ∀ k : ℤ, v (algebraMap (FT m₁ m₂ m₃) _ (tF k)) = v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ k :=
    fun k => by rw [← tF_zpow, map_zpow₀, map_zpow₀]; rfl
  have hsc : ∀ (k : ℤ) (z : FT m₁ m₂ m₃), v (algebraMap (FT m₁ m₂ m₃) _ (tF k * z)) =
      v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ k * v (algebraMap (FT m₁ m₂ m₃) _ z) :=
    fun k z => by rw [map_mul, map_mul, hvt]
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · have hlo : ∀ f : LaurentPolynomial (Fp m₁ m₂ m₃), f ≠ 0 →
        v (algebraMap (FT m₁ m₂ m₃) _ (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f)) =
          v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ ordZero f := fun f hf =>
      val_lo (v.comap (algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)))) hv hx hf
    have hM : ∀ J, plucker wH J ≠ 0 → v (algebraMap (FT m₁ m₂ m₃) _ (tF (-∑ a ∈ J.1, B a) *
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker wH J))) ≤
        v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ aH := fun J hJ => by
      rw [hsc, hlo _ hJ, ← zpow_add₀ hx0]
      exact zp_mono_lt hx hx0 (by have := haH J hJ; linarith)
    have k := key B (fun α => le_max_left _ _) _ hM I
    rw [hsc, hlo _ hI, ← zpow_add₀ hx0] at k
    rw [show ordZero (plucker wU I) - ∑ a ∈ I.1, B a = -∑ a ∈ I.1, B a + ordZero (plucker wU I) by ring]
    exact k
  · have hall : ∀ f : LaurentPolynomial (Fp m₁ m₂ m₃),
        v (algebraMap (FT m₁ m₂ m₃) _ (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f)) ≤ 1 :=
      fun f => val_one (v.comap (algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)))) hv hx f
    obtain ⟨lam, hlam⟩ := hbez
    obtain ⟨I₁, hI₁⟩ : ∃ I₁, v (algebraMap (FT m₁ m₂ m₃) _
        (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker wU I₁))) = 1 := by
      by_contra hne
      have hlt : ∀ I₁, v (algebraMap (FT m₁ m₂ m₃) _
          (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker wU I₁))) < 1 :=
        fun I₁ => lt_of_le_of_ne (hall _) fun h => hne ⟨I₁, h⟩
      have e := congrArg (fun z => v (algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃))
        (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) z))) hlam
      simp only [map_sum, map_one] at e
      have hl : v (∑ I, algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃))
          (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (lam I * plucker wU I))) < 1 := by
        refine Valuation.map_sum_lt v one_ne_zero fun I _ => ?_
        rw [map_mul, map_mul, map_mul]
        calc _ ≤ 1 * v (algebraMap (FT m₁ m₂ m₃) _
              (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker wU I))) :=
              mul_le_mul' (hall _) le_rfl
          _ = _ := one_mul _
          _ < 1 := hlt I
      rw [e] at hl
      exact lt_irrefl _ hl
    have hM : ∀ J, plucker wH J ≠ 0 → v (algebraMap (FT m₁ m₂ m₃) _ (tF (-∑ a ∈ J.1, (fun _ => (0 : ℤ)) a) *
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker wH J))) ≤ 1 := fun J _ => by
      rw [hsc, hx, one_zpow, one_mul]; exact hall _
    have k := key (fun _ => 0) (fun α => by simp [hx]) 1 hM I₁
    rw [hsc, hI₁, hx, one_zpow, mul_one, mul_one, mul_one] at k
    exact k
  · have hhi : ∀ f : LaurentPolynomial (Fp m₁ m₂ m₃), f ≠ 0 →
        v (algebraMap (FT m₁ m₂ m₃) _ (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) f)) =
          v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ degTop f := fun f hf =>
      val_hi (v.comap (algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)))) hv hx hf
    have hM : ∀ J, plucker wH J ≠ 0 → v (algebraMap (FT m₁ m₂ m₃) _ (tF (-∑ a ∈ J.1, E a) *
        algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (plucker wH J))) ≤
        v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ (-bH) := fun J hJ => by
      rw [hsc, hhi _ hJ, ← zpow_add₀ hx0]
      exact zp_mono_gt hx (by have := hbH J hJ; linarith)
    have k := key E (fun α => le_max_right _ _) _ hM I'
    rw [hsc, hhi _ hI', ← zpow_add₀ hx0] at k
    rw [show -(∑ a ∈ I'.1, E a - degTop (plucker wU I')) = -∑ a ∈ I'.1, E a + degTop (plucker wU I') by ring]
    exact k

/-! ## the core inequality -/

theorem degCore : DegCore := by
  intro m₁ m₂ m₃ B E hBE r c wU y wH hind hUmem hymem Lam hLam hδ hint hbez hH I I' hI hI'
  classical
  by_contra hneg
  rw [not_le] at hneg
  -- the matrix `R`
  have hmem : ∀ j, Fin.append
      (fun j a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a)) y j ∈
      Submodule.span (FT m₁ m₂ m₃)
        (Set.range fun j a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH j a)) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact hUmem i
    · rw [Fin.append_right]; exact hymem i
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin (r + c)) (Fin (r + c)) (FT m₁ m₂ m₃), ∀ j,
      ∑ k, R j k • (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wH k a)) =
        Fin.append (fun j a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (wU j a)) y j := by
    choose R hR using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 (hmem j)
    exact ⟨R, hR⟩
  -- the two halves of the degree of `w^H`
  obtain ⟨aH, bH, hab, haH, hbH⟩ : ∃ aH bH : ℤ, 0 ≤ aH + bH ∧
      (∀ J, plucker wH J ≠ 0 → aH ≤ ordZero (plucker wH J) - ∑ a ∈ J.1, B a) ∧
      (∀ J, plucker wH J ≠ 0 → bH ≤ ∑ a ∈ J.1, E a - degTop (plucker wH J)) := by
    by_cases hP : ∃ J, plucker wH J ≠ 0
    · have hPne : (Finset.univ.filter fun J : {J : Finset (Idx m₁ m₂ m₃) // J.card = r + c} =>
          plucker wH J ≠ 0).Nonempty := by
        obtain ⟨J, hJ⟩ := hP
        exact ⟨J, Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ⟩⟩
      obtain ⟨J, hJ, hmin⟩ := Finset.exists_min_image _
        (fun J : {J : Finset (Idx m₁ m₂ m₃) // J.card = r + c} =>
          ordZero (plucker wH J) - ∑ a ∈ J.1, B a) hPne
      obtain ⟨J', hJ', hmin'⟩ := Finset.exists_min_image _
        (fun J : {J : Finset (Idx m₁ m₂ m₃) // J.card = r + c} =>
          ∑ a ∈ J.1, E a - degTop (plucker wH J)) hPne
      exact ⟨_, _, hH J J' (Finset.mem_filter.1 hJ).2 (Finset.mem_filter.1 hJ').2,
        fun K hK => hmin K (Finset.mem_filter.2 ⟨Finset.mem_univ _, hK⟩),
        fun K hK => hmin' K (Finset.mem_filter.2 ⟨Finset.mem_univ _, hK⟩)⟩
    · exact ⟨0, 0, le_rfl, fun K hK => absurd ⟨K, hK⟩ hP, fun K hK => absurd ⟨K, hK⟩ hP⟩
  -- the local bounds
  have key := fun (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ)
      (hv : ∀ k : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _ (cF k)) ≤ 1) =>
    case_bounds B E wU wH (Matrix.of fun i j => Lam i (y j)).det R.det Γ v hv
      (fun N hN MH hMH I => local_scaled B E r c wU y wH R (fun j => (hR j).symm) Lam hLam v
        (hint Γ v hv) N hN MH hMH I) hbez aH bH haH hbH I I' hI hI'
  have hT : algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) TF ≠ 0 :=
    (map_ne_zero _).2 (tF_ne_zero 1)
  -- `det R ≠ 0`
  have hd : R.det ≠ 0 := by
    intro h0
    have h := (key (WithZero (Multiplicative ℤ)) 1 (fun k => Valuation.one_apply_le_one _)).2.1
      (Valuation.one_apply_of_ne_zero hT)
    rw [h0, map_zero, map_zero] at h
    exact hδ ((Valuation.zero_iff _).1 (nonpos_iff_eq_zero.1 h))
  have hd' : algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) R.det ≠ 0 := (map_ne_zero _).2 hd
  -- the small element
  have hfin : ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ),
      (∀ k : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _ (cF k)) ≤ 1) →
      v ((Matrix.of fun i j => Lam i (y j)).det * (algebraMap (FT m₁ m₂ m₃) _ R.det)⁻¹ *
          algebraMap (FT m₁ m₂ m₃) _
            (tF (-(aH - (ordZero (plucker wU I) - ∑ a ∈ I.1, B a))))) ≤ 1 ∧
        (1 < v (algebraMap (FT m₁ m₂ m₃) _ TF) →
          v ((Matrix.of fun i j => Lam i (y j)).det * (algebraMap (FT m₁ m₂ m₃) _ R.det)⁻¹ *
            algebraMap (FT m₁ m₂ m₃) _
              (tF (-(aH - (ordZero (plucker wU I) - ∑ a ∈ I.1, B a))))) < 1) := by
    intro Γ _ v hv
    have hvt : ∀ k : ℤ, v (algebraMap (FT m₁ m₂ m₃) _ (tF k)) = v (algebraMap (FT m₁ m₂ m₃) _ TF) ^ k :=
      fun k => by rw [← tF_zpow, map_zpow₀, map_zpow₀]; rfl
    obtain ⟨k1, k2, k3⟩ := key Γ v hv
    rw [map_mul, map_mul, map_inv₀, hvt]
    exact eps_bound ((Valuation.ne_zero_iff _).2 hT) ((Valuation.ne_zero_iff _).2 hd') _
      (∑ a ∈ I'.1, E a - degTop (plucker wU I')) aH bH (by linarith) k1 k2 k3
  refine noSmall m₁ m₂ m₃ _ ?_ (fun Γ _ v hv => (hfin Γ v hv).1) (fun Γ _ v hv hx => (hfin Γ v hv).2 hx)
  exact mul_ne_zero (mul_ne_zero hδ (inv_ne_zero hd')) ((map_ne_zero _).2 (tF_ne_zero _))

end Circle.QInt

#print axioms Circle.QInt.degCore
