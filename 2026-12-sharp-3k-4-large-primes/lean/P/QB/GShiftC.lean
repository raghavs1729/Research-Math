import P.QB.GShiftB
import Mathlib.Data.Finsupp.MonomialOrder.DegLex

/-!
# QB/GShiftC — Q39 core, part C: connectedness of the monomials of `E` (reduced.md l.44–59)

`D(1,x) · x_v ∂_v E = E · M_v` with `M_v = [x_v(∂_v D + L_v)](1,x)` (from `logDeriv_B`). The monomials of
`D(1,x)` and of `M_v` have positions in one arc of length `c₀`, so for a set `K ⊆ supp E` closed under
adjacency the identity splits: `D(1,x) x_v ∂_v E_K = E_K M_v`. Hence `E_R θ_v E_K = E_K θ_v E_R` for all `v`
(`E_R = E − E_K`), and `not_theta_of_disjoint` (equal leading monomials) gives `E_K = 0` or `E_R = 0`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- the logarithmic derivative of `B = c ∏ D_j(1,x)^{e_j}`, for every variable `v`:
`D(1,x) ∂_v B = B · L_v(1,x)` (the identity inside `atOne_G`, which assumed `v` on the list) -/
theorem logDeriv_B (T : Trio m₁ m₂ m₃) (d : ℕ) (l : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hFp : LaurentPrimitive F) {n : ℕ} (D : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (e : Fin n → ℤ)
    (c : ℂ) (P : ℝ → Prop) (h6 : Eq6Data T d l F P n D e c) (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hB : atOne F = uPoly l * B) (v : Idx m₁ m₂ m₃) :
    atOne (Dprod D) * pderiv v B = B * atOne (Lv D e v) := by
  classical
  set g : Fin n → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun j => atOne (D j)
  set δ := pderiv (R := ℂ) (σ := Idx m₁ m₂ m₃) v
  have hatOne_prod : ∀ (s : Finset (Fin n)) (h : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      atOne (∏ j ∈ s, h j) = ∏ j ∈ s, atOne (h j) := fun s h => by
    simp only [atOne, map_prod]
  have hatOne_mul : ∀ p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ, atOne (p * q) = atOne p * atOne q :=
    fun p q => by simp only [atOne, map_mul]
  have hatOne_sub : ∀ p q : MvPolynomial (ZX m₁ m₂ m₃) ℂ, atOne (p - q) = atOne p - atOne q :=
    fun p q => by simp only [atOne, map_sub]
  have hatOne_C : ∀ a : ℂ, atOne (C a : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = C a := fun a => by
    simp [atOne]
  -- `w = 1` of the pieces
  have hD1 : atOne (Dprod D) = ∏ j, g j := hatOne_prod _ _
  have hL1 : atOne (Lv D e v) = ∑ j, (e j : ℂ) • ((∏ i ∈ Finset.univ.erase j, g i) * δ (g j)) := by
    simp only [Lv, atOne, map_sum, map_mul, map_prod, aeval_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← atOne, atOne_pderiv, MvPolynomial.algebraMap_eq, smul_eq_C_mul]
    simp only [g, atOne, δ]; ring
  -- `u ≠ 0` and `B N = c P`
  have hF1 : atOne F ≠ 0 := atOne_ne_zero hFp
  have hu0 : uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l ≠ 0 := fun h => hF1 (by rw [hB, h, zero_mul])
  set N := ∏ j, g j ^ (-e j).toNat
  set P := ∏ j, g j ^ (e j).toNat
  have hBN : B * N = C c * P := by
    have h := h6.heq
    rw [hB] at h
    apply mul_left_cancel₀ hu0
    simp only [g, N, P] at h ⊢
    linear_combination h
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ =>
    pow_ne_zero _ (atOne_ne_zero (h6.hD j).2.2.1)
  -- logarithmic derivatives
  set Λ : (Fin n → ℕ) → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun k =>
    ∑ j, (k j : MvPolynomial (Idx m₁ m₂ m₃) ℂ) * (∏ i ∈ Finset.univ.erase j, g i) * δ (g j)
  have hN := logDeriv_prod δ Finset.univ g (fun j => (-e j).toNat)
  have hP := logDeriv_prod δ Finset.univ g (fun j => (e j).toNat)
  have hδBN := congrArg δ hBN
  rw [Derivation.leibniz, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at hδBN
  have hΛ : (∑ j, (e j : ℂ) • ((∏ i ∈ Finset.univ.erase j, g i) * δ (g j))) =
      Λ (fun j => (e j).toNat) - Λ (fun j => (-e j).toNat) := by
    simp only [Λ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ((e j : ℤ) : ℂ) = ((e j).toNat : ℂ) - ((-e j).toNat : ℂ) := by
      have := Int.toNat_sub_toNat_neg (e j); exact_mod_cast this.symm
    rw [smul_eq_C_mul, this, map_sub, map_natCast, map_natCast]; ring
  have hkey : (∏ j, g j) * δ B = B * (Λ (fun j => (e j).toNat) - Λ (fun j => (-e j).toNat)) := by
    apply mul_left_cancel₀ hN0
    have e1 : (∏ j, g j) * (B * δ N + N * δ B) = (∏ j, g j) * (C c * δ P) := by rw [hδBN]
    simp only [N, P, Λ] at hN hP e1 hBN ⊢
    linear_combination e1 - B * hN + C c * hP - (Λ (fun j => (e j).toNat)) * hBN
  rw [hD1, hL1, hΛ]
  exact hkey

namespace RedCtx

variable (R : RedCtx m₁ m₂ m₃)

/-- `D(1,x)` -/
abbrev D1 : MvPolynomial (Idx m₁ m₂ m₃) ℂ := atOne R.Dp

/-- the multiplier `M_v = [x_v(∂_v D + L_v)](1,x)` -/
def M (w : Idx m₁ m₂ m₃) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  atOne (X (some w) * (pderiv (some w) R.Dp + Lv R.D R.e w))

lemma D1_ne : R.D1 ≠ 0 := by
  simp only [D1, Dp, Dprod, atOne, map_prod]
  exact Finset.prod_ne_zero_iff.2 fun j _ => atOne_ne_zero (R.h6.hD j).2.2.1

/-- **`D(1,x) x_v ∂_v E = E M_v`** -/
theorem E_identity (w : Idx m₁ m₂ m₃) : R.D1 * (X w * pderiv w R.E) = R.E * R.M w := by
  have hL := logDeriv_B R.T R.d R.l R.F R.hFp R.D R.e R.c _ R.h6 R.B R.hB w
  have hM : R.M w = X w * (pderiv w R.D1 + atOne (Lv R.D R.e w)) := by
    have h1 : R.M w = atOne (X (some w)) * (atOne (pderiv (some w) R.Dp) + atOne (Lv R.D R.e w)) := by
      simp only [M, atOne, map_mul, map_add]
    rw [h1, atOne_pderiv]
    simp [atOne]
  rw [hM]
  simp only [E, Derivation.leibniz, smul_eq_mul]
  linear_combination (X w * R.D1) * hL

/-- the terms of `x_v L_v` lie in the span of `D` -/
lemma inSpan_XL (w : Idx m₁ m₂ m₃) :
    InSpan R.T R.d (X (some w) * Lv R.D R.e w) (loP R.T R.d R.Dp) (hiP R.T R.d R.Dp) := by
  classical
  have e2 : X (some w) * Lv R.D R.e w = ∑ j, C (R.e j : ℂ) * ((∏ i ∈ Finset.univ.erase j, R.D i) *
        (X (some w) * pderiv (some w) (R.D j))) := by
    simp only [Lv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e2]
  refine InSpan.sum _ _ fun j _ => InSpan.C_mul ?_ _
  have hsplit : R.Dp = (∏ i ∈ Finset.univ.erase j, R.D i) * R.D j := by
    simp only [Dp, Dprod]; rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hne : (∏ i ∈ Finset.univ.erase j, R.D i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => R.D_ne i
  have h1 := (inSpan_self (T := R.T) (d := R.d) (∏ i ∈ Finset.univ.erase j, R.D i)).mul
    ((inSpan_self (T := R.T) (d := R.d) (R.D j)).theta (some w))
  rwa [← loP_mul hne (R.D_ne j), ← hiP_mul hne (R.D_ne j), ← hsplit] at h1

lemma inSpan_M (w : Idx m₁ m₂ m₃) :
    InSpan R.T R.d (X (some w) * (pderiv (some w) R.Dp + Lv R.D R.e w))
      (loP R.T R.d R.Dp) (hiP R.T R.d R.Dp) := by
  rw [mul_add]
  exact ((inSpan_self R.Dp).theta (some w)).add (R.inSpan_XL w)

/-- a monomial of an `x`-polynomial sits in the arc `[j₀, j₀ + c₀]` mod one -/
def ArcPos (α : Idx m₁ m₂ m₃ →₀ ℕ) : Prop :=
  ∃ i : ℕ, loP R.T R.d R.Dp ≤ i + R.pos α ∧ i + R.pos α ≤ loP R.T R.d R.Dp + R.c₀

lemma sW_optionElim (α : Idx m₁ m₂ m₃ →₀ ℕ) (i : ℕ) :
    sW R.T R.d (α.optionElim i) = i + R.pos α := by
  rw [R.sW_eq, some_optionElim]; simp [pos]

lemma arcPos_of_inSpan (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hp : InSpan R.T R.d p (loP R.T R.d R.Dp) (hiP R.T R.d R.Dp)) (α : Idx m₁ m₂ m₃ →₀ ℕ)
    (hα : α ∈ (atOne p).support) : R.ArcPos α := by
  rw [mem_support_iff, coeff_atOne] at hα
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  obtain ⟨h1, h2⟩ := hp _ (mem_support_iff.2 hi)
  have h3 := sW_le_eW (T := R.T) (d := R.d) (α.optionElim i)
  rw [R.sW_optionElim] at h1 h3
  have hw : R.c₀ = hiP R.T R.d R.Dp - loP R.T R.d R.Dp := width_eq_hiP_sub_loP _
  exact ⟨i, h1, by linarith⟩

lemma arcPos_D1 (α : Idx m₁ m₂ m₃ →₀ ℕ) (hα : α ∈ R.D1.support) : R.ArcPos α :=
  R.arcPos_of_inSpan _ (inSpan_self _) α hα

lemma arcPos_M (w : Idx m₁ m₂ m₃) (α : Idx m₁ m₂ m₃ →₀ ℕ) (hα : α ∈ (R.M w).support) :
    R.ArcPos α :=
  R.arcPos_of_inSpan _ (R.inSpan_M w) α hα

lemma pos_add (α β : Idx m₁ m₂ m₃ →₀ ℕ) : R.pos (α + β) = R.pos α + R.pos β := by
  simp only [pos, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    mul_add]

/-- supports of products with an arc multiplier -/
lemma supp_mul_arc (P Q : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hQ : ∀ α ∈ Q.support, R.ArcPos α)
    (γ : Idx m₁ m₂ m₃ →₀ ℕ) (hγ : γ ∈ (P * Q).support) :
    ∃ β ∈ P.support, ∃ α, R.ArcPos α ∧ γ = β + α := by
  classical
  obtain ⟨β, hβ, α, hα, rfl⟩ := Finset.mem_add.1 (support_mul P Q hγ)
  exact ⟨β, hβ, α, hQ α hα, rfl⟩

variable (K : Finset (Idx m₁ m₂ m₃ →₀ ℕ))

/-- the part of `E` on `K` -/
def EK : MvPolynomial (Idx m₁ m₂ m₃) ℂ := ∑ β ∈ K, monomial β (R.E.coeff β)

lemma EK_coeff (γ : Idx m₁ m₂ m₃ →₀ ℕ) :
    (R.EK K).coeff γ = if γ ∈ K then R.E.coeff γ else 0 := by
  classical
  simp only [EK, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq]

lemma ER_coeff (γ : Idx m₁ m₂ m₃ →₀ ℕ) :
    (R.E - R.EK K).coeff γ = if γ ∈ K then 0 else R.E.coeff γ := by
  classical
  rw [MvPolynomial.coeff_sub, EK_coeff]; split_ifs <;> simp

/-- **the splitting**: for `K ⊆ supp E` closed under adjacency, `D(1,x) x_v ∂_v E_K = E_K M_v` -/
theorem split (hclosed : ∀ β ∈ K, ∀ γ ∈ R.E.support, R.Adj β γ → γ ∈ K) (w : Idx m₁ m₂ m₃) :
    R.D1 * (X w * pderiv w (R.EK K)) = R.EK K * R.M w := by
  classical
  set EK := R.EK K
  set ER := R.E - R.EK K
  have hE : R.E = EK + ER := by simp [EK, ER]
  -- supports
  have sK : ∀ β ∈ (X w * pderiv w EK).support, β ∈ K := fun β hβ => by
    have := support_theta_subset w EK hβ
    rw [mem_support_iff, R.EK_coeff] at this
    by_contra h; exact this (if_neg h)
  have sK' : ∀ β ∈ EK.support, β ∈ K := fun β hβ => by
    rw [mem_support_iff, R.EK_coeff] at hβ
    by_contra h; exact hβ (if_neg h)
  have sR : ∀ β ∈ (X w * pderiv w ER).support, β ∈ R.E.support ∧ β ∉ K := fun β hβ => by
    have := support_theta_subset w ER hβ
    rw [mem_support_iff, R.ER_coeff] at this
    by_cases h : β ∈ K
    · exact absurd (if_pos h) this
    · rw [if_neg h] at this; exact ⟨mem_support_iff.2 this, h⟩
  have sR' : ∀ β ∈ ER.support, β ∈ R.E.support ∧ β ∉ K := fun β hβ => by
    rw [mem_support_iff, R.ER_coeff] at hβ
    by_cases h : β ∈ K
    · exact absurd (if_pos h) hβ
    · rw [if_neg h] at hβ; exact ⟨mem_support_iff.2 hβ, h⟩
  -- the two regions are disjoint
  have disj : ∀ γ, ∀ β ∈ K, ∀ α, R.ArcPos α → γ = β + α → ∀ β', β' ∈ R.E.support → β' ∉ K →
      ∀ α', R.ArcPos α' → γ = β' + α' → False := by
    intro γ β hβ α ⟨i, hi1, hi2⟩ hγ β' hβ'E hβ'K α' ⟨i', hi1', hi2'⟩ hγ'
    apply hβ'K
    refine hclosed β hβ β' hβ'E ⟨(i : ℤ) - i', ?_⟩
    have hp := congrArg R.pos (hγ.symm.trans hγ')
    rw [R.pos_add, R.pos_add] at hp
    rw [abs_le]; push_cast; constructor <;> linarith
  have hid := R.E_identity w
  rw [hE, map_add, mul_add, mul_add, add_mul] at hid
  ext γ
  have hc := congrArg (fun q => q.coeff γ) hid
  simp only [MvPolynomial.coeff_add] at hc
  by_cases hreg : ∃ β ∈ K, ∃ α, R.ArcPos α ∧ γ = β + α
  · obtain ⟨β, hβ, α, hα, hγ⟩ := hreg
    have z1 : (R.D1 * (X w * pderiv w ER)).coeff γ = 0 := by
      by_contra h
      rw [mul_comm] at h
      obtain ⟨β', hβ', α', hα', hγ'⟩ := R.supp_mul_arc _ _ R.arcPos_D1 γ (mem_support_iff.2 h)
      exact disj γ β hβ α hα hγ β' (sR β' hβ').1 (sR β' hβ').2 α' hα' hγ'
    have z2 : (ER * R.M w).coeff γ = 0 := by
      by_contra h
      obtain ⟨β', hβ', α', hα', hγ'⟩ := R.supp_mul_arc _ _ (R.arcPos_M w) γ (mem_support_iff.2 h)
      exact disj γ β hβ α hα hγ β' (sR' β' hβ').1 (sR' β' hβ').2 α' hα' hγ'
    rw [z1, z2, add_zero, add_zero] at hc
    exact hc
  · push Not at hreg
    have z1 : (R.D1 * (X w * pderiv w EK)).coeff γ = 0 := by
      by_contra h
      rw [mul_comm] at h
      obtain ⟨β, hβ, α, hα, hγ⟩ := R.supp_mul_arc _ _ R.arcPos_D1 γ (mem_support_iff.2 h)
      exact hreg β (sK β hβ) α hα hγ
    have z2 : (EK * R.M w).coeff γ = 0 := by
      by_contra h
      obtain ⟨β, hβ, α, hα, hγ⟩ := R.supp_mul_arc _ _ (R.arcPos_M w) γ (mem_support_iff.2 h)
      exact hreg β (sK' β hβ) α hα hγ
    rw [z1, z2]

end RedCtx

end Circle.QB
