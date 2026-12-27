import P.S3.PolarIIOmega2

/-!
# S3/PolarIIGeneric — the inputs at `τ` have algebraically independent reductions

From `P_list` on each list: `P ≡ ψ(Λ)` with `Λ_l = C_l⁻¹ b''_l`; the substitution `Λ` has a right inverse
(`aeval R ∘ aeval Λ = id`), so `aeval P F` is a unit of `V` for every nonzero polynomial `F` (`P_generic`).
-/

open MvPolynomial Circle Finset
open scoped Matrix

noncomputable section

namespace S3.PII

open PV PI

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

local notation "Ωm" => Ω m₁ m₂ m₃
local notation "cΩ" => algebraMap ℂ (Ω m₁ m₂ m₃)
local notation "vΩ" => PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)

/-- evaluation of a complex polynomial respects congruence of integral points -/
theorem aeval_cong (F : MvPolynomial (Idx m₁ m₂ m₃) ℂ) {P P' : Idx m₁ m₂ m₃ → Ωm}
    (hP : ∀ a, vΩ (P a) ≤ 1) (hP' : ∀ a, vΩ (P' a) ≤ 1) (h : ∀ a, vΩ (P a - P' a) < 1) :
    vΩ (aeval P F) ≤ 1 ∧ vΩ (aeval P' F) ≤ 1 ∧ vΩ (aeval P F - aeval P' F) < 1 := by
  induction F using MvPolynomial.induction_on with
  | C z => simp only [aeval_C, sub_self, map_zero]; exact ⟨val_algC _, val_algC _, zero_lt_one⟩
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨le_trans (Valuation.map_add _ _ _) (max_le hp.1 hq.1),
      le_trans (Valuation.map_add _ _ _) (max_le hp.2.1 hq.2.1), ?_⟩
    rw [add_sub_add_comm]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hp.2.2 hq.2.2)
  | mul_X p a hp =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_le_one' hp.1 (hP a), mul_le_one' hp.2.1 (hP' a), cong_mul hp.1 (hP' a) hp.2.2 (h a)⟩

theorem eVec_zero {l : Fin 3} {a : Idx m₁ m₂ m₃} (ha : listOf a = l) (hj : jIndex a ≠ 0) : eVec l a = 0 := by
  subst ha
  rcases a with i | i | i <;> simp [eVec, listOf, jIndex] at hj ⊢ <;> exact hj

theorem card_Al_pos (hne : ∀ a, (T.digitsOfArc Q IK.cl a).Nonempty) {l : Fin 3}
    (h : 0 < (T.digitsOfList Q IK.cl l).card) : 0 < Fintype.card (Al m₁ m₂ m₃ l) := by
  by_contra h0
  push Not at h0
  have h0' : Fintype.card (Al m₁ m₂ m₃ l) = 0 := by omega
  have hc := card_digitsOfList_eq T Q hne l
  haveI : IsEmpty (Al m₁ m₂ m₃ l) := Fintype.card_eq_zero_iff.1 h0'
  rw [h0', add_zero, Finset.univ_eq_empty, Finset.sum_empty] at hc
  omega

theorem psi_aeval (Λ : Idx m₁ m₂ m₃ → Rvt m₁ m₂ m₃) (F : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    ψ (algebraMap _ (Kvt m₁ m₂ m₃) (aeval Λ F)) = aeval (fun a => ψ (algebraMap _ (Kvt m₁ m₂ m₃) (Λ a))) F := by
  induction F using MvPolynomial.induction_on with
  | C z => rw [aeval_C, aeval_C, ← IsScalarTower.algebraMap_apply, ψ_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add]
  | mul_X p a hp => rw [map_mul, map_mul, map_mul, hp, map_mul, aeval_X, aeval_X]

/-- **the inputs at `τ` are generic** -/
theorem P_generic (hne : ∀ a, (T.digitsOfArc Q IK.cl a).Nonempty) {n : ℕ}
    (hn : ∀ l, n + Fintype.card (Al m₁ m₂ m₃ l) < (T.digitsOfList Q IK.cl l).card)
    {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1) (P : Idx m₁ m₂ m₃ → Ωm)
    (hP : ∀ (l : Fin 3) (a : Al m₁ m₂ m₃ l), ∑ a' : Al m₁ m₂ m₃ l, Gx T Q τ l a' a * P a'.1 = φ (xsE a.1)) :
    (∀ a, vΩ (P a) ≤ 1) ∧ ∀ F : MvPolynomial (Idx m₁ m₂ m₃) ℂ, F ≠ 0 → vΩ (aeval P F) = 1 := by
  classical
  have ha₀ : ∀ l : Fin 3, ∃ a : Al m₁ m₂ m₃ l, jIndex a.1 = 0 := fun l =>
    exists_jIndex (card_Al_pos T Q hne (by have := hn l; omega))
  choose a₀ ha₀ using ha₀
  have hL := fun l => P_list T Q hne (hn l) (a₀ l) hτ hτn (fun a => P a.1) (hP l)
  set Λ : Idx m₁ m₂ m₃ → Rvt m₁ m₂ m₃ := fun a => LamL T Q n (listOf a) (a₀ (listOf a)) ⟨a, rfl⟩
  have hint : ∀ a, vΩ (P a) ≤ 1 := fun a => (hL (listOf a)).1 ⟨a, rfl⟩
  have hcong : ∀ a, vΩ (P a - ψ (algebraMap _ (Kvt m₁ m₂ m₃) (Λ a))) < 1 := fun a => (hL (listOf a)).2.2 ⟨a, rfl⟩
  refine ⟨hint, fun F hF => ?_⟩
  -- the right inverse
  set kQ : ℂ := (Q : ℂ) * (zeta Q ^ n) ^ (Q - 1)
  have hkQ : kQ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne Q)) (pow_ne_zero _ (pow_ne_zero _ zeta_ne_zero'))
  let R : Idx m₁ m₂ m₃ ⊕ Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun o => match o with
    | Sum.inl a => if jIndex a = 0 then 0 else
        ∑ a' : Al m₁ m₂ m₃ (listOf a), MvPolynomial.C (Cmat T Q n (listOf a) (a₀ _) ⟨a, rfl⟩ a') * X a'.1
    | Sum.inr l => MvPolynomial.C kQ⁻¹ *
        ∑ a' : Al m₁ m₂ m₃ l, MvPolynomial.C (Cmat T Q n l (a₀ l) (a₀ l) a') * X a'.1
  have hRb : ∀ (l : Fin 3) (a : Al m₁ m₂ m₃ l), aeval R (bvt Q n l (a₀ l) a) =
      ∑ a' : Al m₁ m₂ m₃ l, MvPolynomial.C (Cmat T Q n l (a₀ l) a a') * X a'.1 := by
    intro l a
    by_cases ha : a = a₀ l
    · subst ha
      rw [bvt, if_pos rfl, map_mul, aeval_C, aeval_X]
      show algebraMap ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) kQ * (MvPolynomial.C kQ⁻¹ * _) = _
      rw [MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hkQ, map_one, one_mul]
    · obtain ⟨a, rfl⟩ := a
      have hj : jIndex a ≠ 0 := fun h => ha (jIndex_inj (h.trans (ha₀ _).symm))
      rw [bvt, if_neg ha, piV, red0_polarSubE, eVec_zero rfl hj, map_zero, mul_zero, sub_zero, aeval_X]
      show (if jIndex a = 0 then 0 else _) = _
      rw [if_neg hj]
  have hRΛ : ∀ a, aeval R (Λ a) = X a := by
    intro a
    have hdet := (hL (listOf a)).2.1
    show aeval R (LamL T Q n (listOf a) (a₀ (listOf a)) ⟨a, rfl⟩) = X a
    rw [LamL, map_sum]
    simp only [map_mul, aeval_C, hRb, mul_sum]
    simp only [MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
    rw [sum_comm]
    simp only [← sum_mul, ← map_sum, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_apply]
    rw [sum_eq_single ⟨a, rfl⟩]
    · rw [if_pos rfl, map_one, one_mul]
    · intro b _ hb; rw [if_neg (Ne.symm hb), map_zero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have hinj : Function.Injective (aeval Λ : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] Rvt m₁ m₂ m₃) := by
    have hc : (aeval R).comp (aeval Λ) = AlgHom.id ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) := by
      apply MvPolynomial.algHom_ext; intro a
      rw [AlgHom.comp_apply, aeval_X, hRΛ, AlgHom.id_apply]
    have e : ∀ z, aeval R (aeval Λ z) = z := fun z => by rw [← AlgHom.comp_apply, hc, AlgHom.id_apply]
    intro x y h
    rw [← e x, ← e y, h]
  have hΛF : aeval Λ F ≠ 0 := fun h => hF (hinj (by rw [h, map_zero]))
  obtain ⟨-, -, h3⟩ := aeval_cong F hint (fun a => val_ψ_le _) hcong
  rw [← psi_aeval] at h3
  exact val_eq_one_of_cong (val_ψ_unit (algv_ne hΛF)) h3

end S3.PII
