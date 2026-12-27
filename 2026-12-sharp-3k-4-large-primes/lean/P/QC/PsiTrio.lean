import P.S5.PsiWindow

/-!
# QC/PsiTrio — the exponent window of `Ψ` (B5.6, `lem:w2-window`) for any trio with lift avoidance

The the width argument block's `S5.psi_window` is stated for a `MatchedMinimum`; its proof uses only `liftAvoid` and
`0 < m₁` (its own header says so). Copied with `MM` replaced by `(T, hav, h₁)`; nothing else changed.
At a quarter model, `1 − a3 = 1/4` (`a3 = 3/4`).
-/

open Matrix Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

theorem one_le_nullity_t (T : Trio m₁ m₂ m₃) (h₁ : 0 < m₁) :
    1 ≤ Fintype.card (Idx m₁ m₂ m₃) - twoR T := by
  have : Nonempty (Idx m₁ m₂ m₃) := ⟨Sum.inl ⟨0, h₁⟩⟩
  have := twoR_lt_card T
  omega

/-- **B5.6** `psi_window` for a trio with lift avoidance and a nonempty first list (copy of the width argument proof) -/
theorem psi_window_t (T : Trio m₁ m₂ m₃) (hav : T.LiftAvoid) (h₁ : 0 < m₁) :
    let r := twoR T / 2
    let B : ℝ := ∑ v, T.startOf v
    let a3 : ℝ := ∑ v, (T.endOf v - T.startOf v)
    twoR T = 2 * r ∧ 1 ≤ Fintype.card (Idx m₁ m₂ m₃) - twoR T ∧
    (∃ I : Finset (Idx m₁ m₂ m₃), ∃ hI : Iᶜ.card = 2 * r, psiCoord T r I hI ≠ 0) ∧
    ∀ (I : Finset (Idx m₁ m₂ m₃)) (hI : Iᶜ.card = 2 * r),
      ∃ (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (N : ℕ),
        psiCoord T r I hI * genPt (none : ZX m₁ m₂ m₃) ^ N = algebraMap _ _ f ∧
        ∀ c ∈ f.support,
          let k : ℝ := (c none : ℝ) - N
          ∑ v ∈ I, T.startOf v - B ≤ k + ∑ a, (c (some a) : ℝ) * T.startOf a ∧
          k + ∑ a, (c (some a) : ℝ) * T.endOf a ≤ ∑ v ∈ I, T.endOf v - B + (1 - a3) := by
  classical
  intro r B a3
  refine ⟨twoR_eq_two_mul T, one_le_nullity_t T h₁, exists_psiCoord_ne_zero T, fun I hI => ?_⟩
  set z : Kzx m₁ m₂ m₃ := genPt (none : ZX m₁ m₂ m₃)
  have hz : z ≠ 0 := genPt_none_ne_zero
  have hz1 : z - 1 ≠ 0 := genPt_none_sub_one_ne_zero
  set e : Fin (2 * r) → Idx m₁ m₂ m₃ := fun k => (Iᶜ.equivFin.symm (k.cast hI.symm) : Idx m₁ m₂ m₃)
  have hsumI : ∀ F : Idx m₁ m₂ m₃ → ℝ, ∑ k, F (e k) = ∑ v ∈ Iᶜ, F v := by
    intro F
    rw [← Finset.sum_coe_sort Iᶜ]
    exact Fintype.sum_equiv ((finCongr hI.symm).trans Iᶜ.equivFin.symm) _ _ (fun k => by simp [e])
  set P := pf ((omegaPoly T).submatrix e e)
  obtain ⟨G, hG⟩ := pow_dvd_pf_omegaPoly T e
  set n := (kMax T).toNat
  have hn : (n : ℝ) = (kMax T : ℝ) := by
    have := Int.toNat_of_nonneg (kMax_nonneg T)
    exact_mod_cast this
  set M' : Matrix (Fin (2 * r)) (Fin (2 * r)) (Kzx m₁ m₂ m₃) := fun k l => omegaGen T (e k) (e l)
  have halt : M'.IsAltMat :=
    ⟨fun k => (omegaGen_alt T).1 _, fun k l => (omegaGen_alt T).2 _ _⟩
  -- `alg P = z^{n r} Pf M'`
  have h1 : algebraMap (SZ m₁ m₂ m₃) (Kzx m₁ m₂ m₃) P = z ^ (n * r) * pf M' := by
    rw [← pf_map]
    have : ((omegaPoly T).submatrix e e).map (algebraMap (SZ m₁ m₂ m₃) (Kzx m₁ m₂ m₃)) =
        (z ^ n) • M' := by
      ext k l
      have := congrFun (congrFun (omegaPoly_map T) (e k)) (e l)
      rw [map_apply, Matrix.smul_apply] at this
      rw [map_apply, submatrix_apply, this, Matrix.smul_apply]
    rw [this, pf_smul, show 2 * r / 2 = r by omega, ← pow_mul]
  refine ⟨G, n * r, ?_, fun c hc => ?_⟩
  · -- `Ψ_I · z^{n r} = G`
    have hpsi : psiCoord T r I hI = pfDef r M' / (z - 1) ^ (r - 1) := rfl
    rw [hpsi, pfDef_eq_pf r M' halt]
    have key : z ^ (n * r) * pf M' =
        (z - 1) ^ (r - 1) * algebraMap (SZ m₁ m₂ m₃) (Kzx m₁ m₂ m₃) G := by
      rw [← h1, show P = _ from hG, map_mul, map_pow, map_sub, map_one]
      rfl
    have hz1r : (z - 1) ^ (r - 1) ≠ 0 := pow_ne_zero _ hz1
    field_simp
    linear_combination key
  · -- the window
    dsimp only
    obtain ⟨hlow, hup⟩ := pf_omegaPoly_bounds T hav e
    obtain ⟨hp1, hp2, hp3⟩ := X_sub_one_pow_props (r - 1)
    have hPG : P = Polynomial.aeval (MvPolynomial.X none)
        ((Polynomial.X - Polynomial.C 1 : Polynomial ℂ) ^ (r - 1)) * G := by
      rw [show P = _ from hG, X_sub_one_pow_eq]
    obtain ⟨c', hc', hc'le⟩ := div_low _ (r - 1) hp1 hp2 G T.startOf c hc
    obtain ⟨c'', hc'', hc''le⟩ := div_up _ (r - 1) hp1 hp3 G T.endOf c hc
    rw [← hPG] at hc' hc''
    have l1 := hlow c' hc'
    have u1 := hup c'' hc''
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsumI] at l1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, hsumI] at u1
    have hB : ∑ v ∈ Iᶜ, T.startOf v + ∑ v ∈ I, T.startOf v = B := Finset.sum_compl_add_sum I _
    have hE : ∑ v ∈ Iᶜ, T.endOf v + ∑ v ∈ I, T.endOf v = ∑ v, T.endOf v :=
      Finset.sum_compl_add_sum I _
    have ha3 : a3 = ∑ v, T.endOf v - B := by
      simp only [a3, B, Finset.sum_sub_distrib]
    have hr1 : (r : ℝ) - 1 ≤ ((r - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h]; simp
      · rw [Nat.cast_sub h]; simp
    simp only [nuW] at hc'le hc''le l1 u1
    push_cast at l1 u1 ⊢
    rw [hn]
    constructor
    · linarith
    · linarith

/-- **the Pfaffian factor `G` and its weights**: `pf(ω̃_{Iᶜ}) = (z − 1)^{r−1} G`, and every monomial `c` of `G`
satisfies `N + Σ_{v∈I} b_v − B ≤ ν_b(c)` and `ν_e(c) ≤ N + Σ_{v∈I} e_v − B + (1 − a3)`, `N = r·Kmax`
(the content of `psi_window` before dividing by `z^N`). -/
theorem pfG_window (T : Trio m₁ m₂ m₃) (hav : T.LiftAvoid) {r : ℕ} (I : Finset (Idx m₁ m₂ m₃))
    (hI : Iᶜ.card = 2 * r) :
    let e : Fin (2 * r) → Idx m₁ m₂ m₃ := fun k => (Iᶜ.equivFin.symm (k.cast hI.symm) : Idx m₁ m₂ m₃)
    let B : ℝ := ∑ v, T.startOf v
    let a3 : ℝ := ∑ v, (T.endOf v - T.startOf v)
    ∃ G : SZ m₁ m₂ m₃, pf ((omegaPoly T).submatrix e e) = (MvPolynomial.X none - 1) ^ (r - 1) * G ∧
      ∀ c ∈ G.support,
        ((kMax T).toNat * r : ℝ) + ∑ v ∈ I, T.startOf v - B ≤ nuW T.startOf c ∧
        nuW T.endOf c ≤ ((kMax T).toNat * r : ℝ) + ∑ v ∈ I, T.endOf v - B + (1 - a3) := by
  classical
  intro e B a3
  have hsumI : ∀ F : Idx m₁ m₂ m₃ → ℝ, ∑ k, F (e k) = ∑ v ∈ Iᶜ, F v := by
    intro F
    rw [← Finset.sum_coe_sort Iᶜ]
    exact Fintype.sum_equiv ((finCongr hI.symm).trans Iᶜ.equivFin.symm) _ _ (fun k => by simp [e])
  set P := pf ((omegaPoly T).submatrix e e)
  obtain ⟨G, hG⟩ := pow_dvd_pf_omegaPoly T e
  set n := (kMax T).toNat
  have hn : (n : ℝ) = (kMax T : ℝ) := by
    have := Int.toNat_of_nonneg (kMax_nonneg T)
    exact_mod_cast this
  refine ⟨G, hG, fun c hc => ?_⟩
  obtain ⟨hlow, hup⟩ := pf_omegaPoly_bounds T hav e
  obtain ⟨hp1, hp2, hp3⟩ := X_sub_one_pow_props (r - 1)
  have hPG : P = Polynomial.aeval (MvPolynomial.X none)
      ((Polynomial.X - Polynomial.C 1 : Polynomial ℂ) ^ (r - 1)) * G := by
    rw [show P = _ from hG, X_sub_one_pow_eq]
  obtain ⟨c', hc', hc'le⟩ := div_low _ (r - 1) hp1 hp2 G T.startOf c hc
  obtain ⟨c'', hc'', hc''le⟩ := div_up _ (r - 1) hp1 hp3 G T.endOf c hc
  rw [← hPG] at hc' hc''
  have l1 := hlow c' hc'
  have u1 := hup c'' hc''
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsumI] at l1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, hsumI] at u1
  have hB : ∑ v ∈ Iᶜ, T.startOf v + ∑ v ∈ I, T.startOf v = B := Finset.sum_compl_add_sum I _
  have hE : ∑ v ∈ Iᶜ, T.endOf v + ∑ v ∈ I, T.endOf v = ∑ v, T.endOf v :=
    Finset.sum_compl_add_sum I _
  have ha3 : a3 = ∑ v, T.endOf v - B := by
    simp only [a3, B, Finset.sum_sub_distrib]
  have hr1 : (r : ℝ) - 1 ≤ ((r - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h]; simp
    · rw [Nat.cast_sub h]; simp
  push_cast at l1 u1 ⊢
  rw [hn]
  constructor
  · linarith
  · linarith

end Circle.S5
