import P.QC.DegKernel

/-!
# QC2CPEchelon — an integral echelon basis from a Plücker window

`echelon_integral`: if the Plücker vector of an independent family `w`, rescaled by `κ`, satisfies the
window `v (κ · plk w I) ≤ ∏_{a ∈ I} v (c a)`, then the span of `w` has a family `h` with `v (h j a) ≤ v (c a)`
whose `p`-fold determinants are those of `w` times `κ / u`, `v u ≤ 1`.

Proof: choose the minor maximising `v (minor) / ∏ v (c)`; normalise by it (Cramer's rule).
-/

open Finset Matrix

noncomputable section

namespace Circle.QC2.CP

/-- the minor of `w` on the columns `f 0, …, f (p-1)` (any map `f`) -/
def minorDet {L : Type*} [CommRing L] {ι : Type*} {p : ℕ} (w : Fin p → ι → L) (f : Fin p → ι) : L :=
  (Matrix.of fun j k : Fin p => w j (f k)).det

theorem minorDet_injective {L : Type*} [CommRing L] {ι : Type*} {p : ℕ} {w : Fin p → ι → L}
    {f : Fin p → ι} (h : minorDet w f ≠ 0) : Function.Injective f := by
  intro a b hab
  by_contra hne
  exact h (Matrix.det_zero_of_column_eq hne (fun j => by simp only [Matrix.of_apply, hab]))

theorem exists_minorDet_ne_zero {L : Type*} [Field L] {ι : Type*} [Fintype ι] {p : ℕ}
    (w : Fin p → ι → L) (hw : LinearIndependent L w) : ∃ f, minorDet w f ≠ 0 := by
  classical
  have hrk : (Matrix.of w).rank = p := QC.rank_of_rows_indep (Matrix.of w) hw
  obtain ⟨r, c, h⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (Matrix.of w)
  revert r c h
  generalize (Matrix.of w).rank = n at hrk ⊢
  subst hrk
  intro r c h
  have hr : Function.Injective r := by
    intro a b hab
    by_contra hne
    exact h (Matrix.det_zero_of_row_eq hne (by ext k; simp only [Matrix.submatrix_apply, hab]))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective r (Finite.injective_iff_bijective.1 hr)
  refine ⟨c, fun h0 => h ?_⟩
  have e : (Matrix.of w).submatrix r c = (Matrix.of fun j k : Fin n => w j (c k)).submatrix σ id := rfl
  rw [e, Matrix.det_permute]
  unfold minorDet at h0
  rw [h0, mul_zero]

theorem minorDet_eq_plk {L : Type*} [CommRing L] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (w : Fin p → ι → L) (f : Fin p → ι) (hf : Function.Injective f) :
    ∃ I : {I : Finset ι // I.card = p}, I.1 = univ.image f ∧
      (minorDet w f = QC.plk w I ∨ minorDet w f = -QC.plk w I) := by
  have hcard : (univ.image f).card = p := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  refine ⟨⟨univ.image f, hcard⟩, rfl, ?_⟩
  have hmem : ∀ k, f k ∈ univ.image f := fun k => mem_image_of_mem f (mem_univ k)
  let e : Fin p → ι := fun k => ((univ.image f).equivFin.symm (k.cast hcard.symm) : ι)
  let s : Fin p → Fin p := fun k => ((univ.image f).equivFin ⟨f k, hmem k⟩).cast hcard
  have hes : ∀ k, e (s k) = f k := by
    intro k
    simp only [e, s, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
  have hs : Function.Injective s := fun a b hab => hf (by rw [← hes a, ← hes b, hab])
  let σ : Equiv.Perm (Fin p) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)
  have hD : minorDet w f = (Equiv.Perm.sign σ : ℤ) * QC.plk w ⟨univ.image f, hcard⟩ := by
    rw [QC.plk, ← Matrix.det_permute']
    unfold minorDet
    congr 1
    ext j k
    show w j (f k) = w j (e (s k))
    rw [hes]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · left; rw [hD, h]; simp
  · right; rw [hD, h]; simp

section ordered

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

private theorem cross_le {a b P Q : Γ} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : a * P⁻¹ ≤ b * Q⁻¹) :
    a * Q ≤ b * P := by
  have h1 := mul_le_mul' h (le_refl (P * Q))
  have e1 : a * P⁻¹ * (P * Q) = a * Q := by rw [mul_assoc, inv_mul_cancel_left₀ hP]
  have e2 : b * Q⁻¹ * (P * Q) = b * P := by rw [mul_comm P Q, mul_assoc, inv_mul_cancel_left₀ hQ]
  rwa [e1, e2] at h1

private theorem cancel_le {x y t : Γ} (ht : t ≠ 0) (h : x * t ≤ y * t) : x ≤ y := by
  have h1 := mul_le_mul' h (le_refl t⁻¹)
  rwa [mul_inv_cancel_right₀ ht, mul_inv_cancel_right₀ ht] at h1

end ordered

theorem echelon_integral {L : Type*} [Field L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (w : Fin p → ι → L) (hw : LinearIndependent L w)
    (c : ι → L) (hc : ∀ a, c a ≠ 0) (κ : L) (Ψ : {I : Finset ι // I.card = p} → L)
    (hΨ : ∀ I, κ * QC.plk w I = Ψ I ∨ κ * QC.plk w I = -Ψ I)
    (hwin : ∀ I : {I : Finset ι // I.card = p}, v (Ψ I) ≤ ∏ a ∈ I.1, v (c a)) :
    ∃ (h : Fin p → ι → L) (u : L), (∀ j, h j ∈ Submodule.span L (Set.range w)) ∧
      (∀ j a, v (h j a) ≤ v (c a)) ∧ v u ≤ 1 ∧
      ∀ ℓ : Fin p → (ι → L) →ₗ[L] L,
        κ * (Matrix.of fun i j : Fin p => ℓ i (w j)).det =
          u * (Matrix.of fun i j : Fin p => ℓ i (h j)).det := by
  classical
  obtain ⟨f₁, hf₁⟩ := exists_minorDet_ne_zero w hw
  have hvc : ∀ a, v (c a) ≠ 0 := fun a => (v.ne_zero_iff).2 (hc a)
  have hP : ∀ f : Fin p → ι, (∏ k, v (c (f k))) ≠ 0 := fun f =>
    Finset.prod_ne_zero_iff.2 fun k _ => hvc _
  obtain ⟨f₀, -, hmax⟩ := Finset.exists_max_image (univ : Finset (Fin p → ι))
    (fun f => v (minorDet w f) * (∏ k, v (c (f k)))⁻¹) ⟨f₁, mem_univ _⟩
  have hD0 : minorDet w f₀ ≠ 0 := by
    intro h0
    have h1 := hmax f₁ (mem_univ _)
    simp only [h0, map_zero, zero_mul] at h1
    exact mul_ne_zero ((v.ne_zero_iff).2 hf₁) (inv_ne_zero (hP f₁)) (nonpos_iff_eq_zero.1 h1)
  have hmax' : ∀ f, v (minorDet w f) * ∏ k, v (c (f₀ k)) ≤ v (minorDet w f₀) * ∏ k, v (c (f k)) :=
    fun f => cross_le (hP f) (hP f₀) (hmax f (mem_univ _))
  set A : Matrix (Fin p) (Fin p) L := Matrix.of fun j k => w j (f₀ k) with hAdef
  have hA : A.det = minorDet w f₀ := rfl
  have hA0 : A.det ≠ 0 := hD0
  have hAu : IsUnit A.det := hA0.isUnit
  have hC0 : (∏ k, c (f₀ k)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc _
  refine ⟨fun j => c (f₀ j) • ∑ k, A⁻¹ j k • w k, κ * A.det * (∏ k, c (f₀ k))⁻¹, ?_, ?_, ?_, ?_⟩
  · intro j
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  · intro j a
    have hadj : A.adjugate = A.det • A⁻¹ := by
      rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hAu, one_smul]
    have e1 : minorDet w (Function.update f₀ j a) = (A.updateCol j (fun k => w k a)).det := by
      unfold minorDet
      congr 1
      ext i k
      simp only [Matrix.of_apply, Matrix.updateCol_apply, Function.update_apply, hAdef]
      split_ifs <;> rfl
    have e2 : (c (f₀ j) • ∑ k, A⁻¹ j k • w k) a = c (f₀ j) * (A⁻¹ *ᵥ fun k => w k a) j := by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have hentry : (c (f₀ j) • ∑ k, A⁻¹ j k • w k) a * A.det =
        c (f₀ j) * minorDet w (Function.update f₀ j a) := by
      rw [e2, e1, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hadj, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul]
      ring
    have e := congrArg v hentry
    rw [map_mul, map_mul, hA] at e
    have m := hmax' (Function.update f₀ j a)
    have hp0 : ∏ k, v (c (f₀ k)) = v (c (f₀ j)) * ∏ k ∈ univ.erase j, v (c (f₀ k)) :=
      (mul_prod_erase univ _ (mem_univ j)).symm
    have hp1 : ∏ k, v (c (Function.update f₀ j a k)) = v (c a) * ∏ k ∈ univ.erase j, v (c (f₀ k)) := by
      rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
      congr 1
      apply prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (ne_of_mem_erase hk)]
    have hQ : (∏ k ∈ univ.erase j, v (c (f₀ k))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hvc _
    rw [hp0, hp1] at m
    set Q := ∏ k ∈ univ.erase j, v (c (f₀ k))
    have hvD : v (minorDet w f₀) ≠ 0 := (v.ne_zero_iff).2 hD0
    apply cancel_le (mul_ne_zero hvD hQ)
    calc v ((c (f₀ j) • ∑ k, A⁻¹ j k • w k) a) * (v (minorDet w f₀) * Q)
        = v (minorDet w (Function.update f₀ j a)) * (v (c (f₀ j)) * Q) := by
          rw [← mul_assoc, e, mul_comm (v (c (f₀ j))), mul_assoc]
      _ ≤ v (minorDet w f₀) * (v (c a) * Q) := m
      _ = v (c a) * (v (minorDet w f₀) * Q) := mul_left_comm _ _ _
  · obtain ⟨I, hI, hpm⟩ := minorDet_eq_plk w f₀ (minorDet_injective hD0)
    have hvD : v (κ * A.det) = v (Ψ I) := by
      rw [hA]
      rcases hpm with h1 | h1 <;> rcases hΨ I with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2, Valuation.map_neg]
      · rw [h1, mul_neg, h2, Valuation.map_neg]
      · rw [h1, mul_neg, h2, neg_neg]
    have hprod : ∏ a ∈ I.1, v (c a) = ∏ k, v (c (f₀ k)) := by
      rw [hI, prod_image (fun x _ y _ h => minorDet_injective hD0 h)]
    have h3 := hwin I
    rw [hprod, ← hvD] at h3
    rw [map_mul, map_inv₀, map_prod]
    calc v (κ * A.det) * (∏ k, v (c (f₀ k)))⁻¹ ≤ (∏ k, v (c (f₀ k))) * (∏ k, v (c (f₀ k)))⁻¹ :=
          mul_le_mul' h3 le_rfl
      _ = 1 := mul_inv_cancel₀ (hP f₀)
  · intro ℓ
    have hB : (Matrix.of fun k j : Fin p => c (f₀ j) * A⁻¹ j k) =
        (Matrix.diagonal (fun j => c (f₀ j)) * A⁻¹)ᵀ := by
      ext k j
      rw [Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.of_apply]
    have hmat : (Matrix.of fun i j : Fin p => ℓ i (c (f₀ j) • ∑ k, A⁻¹ j k • w k)) =
        (Matrix.of fun i k : Fin p => ℓ i (w k)) * (Matrix.of fun k j : Fin p => c (f₀ j) * A⁻¹ j k) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    rw [hmat, hB, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    field_simp

end Circle.QC2.CP

#print axioms Circle.QC2.CP.echelon_integral
