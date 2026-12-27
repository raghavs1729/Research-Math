import P.QB.GShiftC

/-!
# QB/GShiftD — Q39 core, part D: connectedness and `G_v = w^{k_v} G_{v₀}` (`G_shift'`)
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

namespace RedCtx

variable (R : RedCtx m₁ m₂ m₃)

/-- `E_K θ_v E_R = E_R θ_v E_K` -/
theorem relation (K : Finset (Idx m₁ m₂ m₃ →₀ ℕ))
    (hclosed : ∀ β ∈ K, ∀ γ ∈ R.E.support, R.Adj β γ → γ ∈ K) (w : Idx m₁ m₂ m₃) :
    R.EK K * (X w * pderiv w (R.E - R.EK K)) = (R.E - R.EK K) * (X w * pderiv w (R.EK K)) := by
  have h1 := R.split K hclosed w
  have h2 := R.E_identity w
  have h3 : R.D1 * (R.EK K * (X w * pderiv w R.E) - R.E * (X w * pderiv w (R.EK K))) = 0 := by
    linear_combination (R.EK K) * h2 - R.E * h1
  have h4 := (mul_eq_zero.1 h3).resolve_left R.D1_ne
  rw [map_sub]
  linear_combination h4

/-- **connectedness of `supp E`** (reduced.md l.44–59) -/
theorem connected (K : Finset (Idx m₁ m₂ m₃ →₀ ℕ)) (hKs : K ⊆ R.E.support)
    (hclosed : ∀ β ∈ K, ∀ γ ∈ R.E.support, R.Adj β γ → γ ∈ K) (hne : K.Nonempty) :
    R.E.support ⊆ K := by
  classical
  intro γ hγ
  by_contra hγK
  obtain ⟨β, hβ⟩ := hne
  have hER : R.E - R.EK K ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff γ) h
    simp only [R.ER_coeff, if_neg hγK] at this
    exact (mem_support_iff.1 hγ) (by simpa using this)
  have hEK : R.EK K ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff β) h
    simp only [R.EK_coeff, if_pos hβ] at this
    exact (mem_support_iff.1 (hKs hβ)) (by simpa using this)
  have hdisj : Disjoint (R.EK K).support (R.E - R.EK K).support := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_support_iff, R.EK_coeff] at hx
    rw [mem_support_iff, R.ER_coeff] at hx'
    by_cases h : x ∈ K
    · exact hx' (if_pos h)
    · exact hx (if_neg h)
  let ord : LinearOrder (Idx m₁ m₂ m₃) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have wf : @WellFoundedGT (Idx m₁ m₂ m₃) ord.toLT := @Finite.to_wellFoundedGT _ _ ord.toPreorder
  exact not_theta_of_disjoint (@MonomialOrder.degLex _ ord wf) _ _ hEK hER hdisj
    (R.relation K hclosed)

lemma uPoly_ne : uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) R.l ≠ 0 := fun h =>
  atOne_ne_zero R.hFp (by rw [R.hB, h, zero_mul])

lemma exists_on_list : ∃ v : Idx m₁ m₂ m₃, listOf v = R.l := by
  by_contra h
  push Not at h
  apply R.uPoly_ne
  simp only [uPoly]
  rw [Finset.sum_eq_zero]
  intro a ha
  exact absurd (Finset.mem_filter.1 ha).2 (h a)

lemma E_ne : R.E ≠ 0 := by
  refine mul_ne_zero R.D1_ne fun hB => ?_
  exact atOne_ne_zero R.hFp (by rw [R.hB, hB, mul_zero])

/-- the powers of `G_v` and `G_{v₀}` differ by a constant on `supp E` -/
theorem r_shift (v v₀ : Idx m₁ m₂ m₃) (hv : listOf v = R.l) (hv₀ : listOf v₀ = R.l)
    (β₀ : Idx m₁ m₂ m₃ →₀ ℕ) (hβ₀ : β₀ ∈ R.E.support) :
    ∀ β ∈ R.E.support, (R.r v β : ℤ) - R.r v₀ β = (R.r v β₀ : ℤ) - R.r v₀ β₀ := by
  classical
  set K := R.E.support.filter fun β => (R.r v β : ℤ) - R.r v₀ β = (R.r v β₀ : ℤ) - R.r v₀ β₀
  have hsub := R.connected K (Finset.filter_subset _ _) ?_ ⟨β₀, Finset.mem_filter.2 ⟨hβ₀, rfl⟩⟩
  · intro β hβ
    exact (Finset.mem_filter.1 (hsub hβ)).2
  · intro β hβ γ hγ ⟨z, hz⟩
    obtain ⟨hβE, hβK⟩ := Finset.mem_filter.1 hβ
    refine Finset.mem_filter.2 ⟨hγ, ?_⟩
    have e1 := R.stepE v hv β γ hβE hγ z hz
    have e2 := R.stepE v₀ hv₀ β γ hβE hγ z hz
    linarith

lemma optionElim_sub_single (β : Idx m₁ m₂ m₃ →₀ ℕ) (i s : ℕ) :
    β.optionElim i - Finsupp.single none s = β.optionElim (i - s) := by
  ext o; rcases o with _ | a <;> simp

/-- `X^s G_v = X^t G_{v₀}` when `t − s` is the shift -/
theorem shift_eq (v v₀ : Idx m₁ m₂ m₃) (hv : listOf v = R.l) (hv₀ : listOf v₀ = R.l)
    (κ : ℤ) (hκ : ∀ β ∈ R.E.support, (R.r v β : ℤ) = R.r v₀ β + κ) (s t : ℕ) (hst : (t : ℤ) - s = κ) :
    X none ^ s * R.G v = X none ^ t * R.G v₀ := by
  classical
  ext c
  rw [← optionElim_some_none c]
  set β := c.some
  set i := c none
  rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial_mul', coeff_monomial_mul']
  simp only [Finsupp.single_le_iff, Finsupp.optionElim_apply_none, one_mul]
  by_cases hβ : β ∈ R.E.support
  · have hr := hκ β hβ
    split_ifs with h1 h2 h2
    · rw [optionElim_sub_single, optionElim_sub_single, R.Gform v hv, R.Gform v₀ hv₀]
      simp only [hβ, true_and]
      congr 1
      apply propext; constructor <;> intro h <;> omega
    · rw [optionElim_sub_single, R.Gform v hv]
      simp only [hβ, true_and]
      rw [if_neg]; omega
    · rw [optionElim_sub_single, R.Gform v₀ hv₀]
      simp only [hβ, true_and]
      rw [if_neg]; omega
    · rfl
  · split_ifs <;> simp [optionElim_sub_single, R.Gform v hv, R.Gform v₀ hv₀, hβ]

/-- **`G_shift`**, from the context -/
theorem G_shift' : ∃ (H : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k : Idx m₁ m₂ m₃ → ℕ) (N : ℕ),
    (∃ a, listOf a = R.l ∧ k a = 0) ∧
    ∀ v, listOf v = R.l → X none ^ N * R.G v = X none ^ k v * H := by
  classical
  obtain ⟨v₀, hv₀⟩ := R.exists_on_list
  obtain ⟨β₀, hβ₀⟩ : R.E.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.1 fun h => R.E_ne (MvPolynomial.support_eq_empty.1 h)
  set κ : Idx m₁ m₂ m₃ → ℤ := fun v => (R.r v β₀ : ℤ) - R.r v₀ β₀
  set S := Finset.univ.filter fun v : Idx m₁ m₂ m₃ => listOf v = R.l
  obtain ⟨a, haS, hamin⟩ := S.exists_min_image κ ⟨v₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv₀⟩⟩
  have ha : listOf a = R.l := (Finset.mem_filter.1 haS).2
  set m := κ a
  set N := (-m).toNat
  refine ⟨X none ^ (N + m).toNat * R.G v₀, fun v => (κ v - m).toNat, N, ⟨a, ha, by simp [m]⟩,
    fun v hv => ?_⟩
  have hvS : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
  have hmv : m ≤ κ v := hamin v hvS
  rw [← mul_assoc, ← pow_add]
  apply R.shift_eq v v₀ hv hv₀ (κ v)
  · intro β hβ
    have := R.r_shift v v₀ hv hv₀ β₀ hβ₀ β hβ
    simp only [κ]; linarith
  · have h1 : ((κ v - m).toNat : ℤ) = κ v - m := Int.toNat_of_nonneg (by linarith)
    have h2 : ((N + m).toNat : ℤ) = N + m := Int.toNat_of_nonneg (by simp only [N]; omega)
    push_cast [h1, h2]
    ring

end RedCtx

end Circle.QB
