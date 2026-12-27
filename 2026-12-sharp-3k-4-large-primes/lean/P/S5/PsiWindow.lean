import P.S5.PsiWinD

/-!
# S5/PsiWindow — outline statement **B5.6** `psi_window`, proved

Conjuncts: `twoR = 2r` (S5/PsiEven), `1 ≤ |D| − 2r` (S5/PsiBasic), some `Ψ_I ≠ 0` (S5/PsiNonzero), and the
exponent window: `Pf(ω_{Iᶜ}) = z^{−r·Kmax} Pf(ω̃_{Iᶜ})`, `Pf(ω̃_{Iᶜ}) = (z − 1)^{r−1} G` (S5/PsiWinC), so
`Ψ_I · z^{r·Kmax} = G`; the weight bounds of `Pf(ω̃_{Iᶜ})` (S5/PsiWinB) pass to `G` (S5/PsiWinD).
Only the field `liftAvoid` of `MatchedMinimum` is used (and `counts` for `p ≥ 1`); `hU`, `hstrip` are not.
-/

open Matrix Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- **B5.6** `psi_window` (outline statement, graphroots.md l.14–43) -/
theorem psi_window' (MM : MatchedMinimum m₁ m₂ m₃) :
    let r := twoR MM.T / 2
    let B : ℝ := ∑ v, MM.T.startOf v
    let a3 : ℝ := ∑ v, (MM.T.endOf v - MM.T.startOf v)
    twoR MM.T = 2 * r ∧ 1 ≤ Fintype.card (Idx m₁ m₂ m₃) - twoR MM.T ∧
    (∃ I : Finset (Idx m₁ m₂ m₃), ∃ hI : Iᶜ.card = 2 * r, psiCoord MM.T r I hI ≠ 0) ∧
    ∀ (I : Finset (Idx m₁ m₂ m₃)) (hI : Iᶜ.card = 2 * r),
      ∃ (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (N : ℕ),
        psiCoord MM.T r I hI * genPt (none : ZX m₁ m₂ m₃) ^ N = algebraMap _ _ f ∧
        ∀ c ∈ f.support,
          let k : ℝ := (c none : ℝ) - N
          ∑ v ∈ I, MM.T.startOf v - B ≤ k + ∑ a, (c (some a) : ℝ) * MM.T.startOf a ∧
          k + ∑ a, (c (some a) : ℝ) * MM.T.endOf a ≤ ∑ v ∈ I, MM.T.endOf v - B + (1 - a3) := by
  classical
  intro r B a3
  refine ⟨twoR_eq_two_mul MM.T, one_le_nullity MM, exists_psiCoord_ne_zero MM.T, fun I hI => ?_⟩
  set T := MM.T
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
    obtain ⟨hlow, hup⟩ := pf_omegaPoly_bounds T MM.liftAvoid e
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
      simp only [a3, B, T, Finset.sum_sub_distrib]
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

/-- B5.6 (same statement; `hU`, `hstrip` are not used) -/
theorem psi_window (hU : UnitaryRankBound) (hstrip : StripTheorem) (MM : MatchedMinimum m₁ m₂ m₃) :
    let r := twoR MM.T / 2
    let B : ℝ := ∑ v, MM.T.startOf v
    let a3 : ℝ := ∑ v, (MM.T.endOf v - MM.T.startOf v)
    twoR MM.T = 2 * r ∧ 1 ≤ Fintype.card (Idx m₁ m₂ m₃) - twoR MM.T ∧
    (∃ I : Finset (Idx m₁ m₂ m₃), ∃ hI : Iᶜ.card = 2 * r, psiCoord MM.T r I hI ≠ 0) ∧
    ∀ (I : Finset (Idx m₁ m₂ m₃)) (hI : Iᶜ.card = 2 * r),
      ∃ (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (N : ℕ),
        psiCoord MM.T r I hI * genPt (none : ZX m₁ m₂ m₃) ^ N = algebraMap _ _ f ∧
        ∀ c ∈ f.support,
          let k : ℝ := (c none : ℝ) - N
          ∑ v ∈ I, MM.T.startOf v - B ≤ k + ∑ a, (c (some a) : ℝ) * MM.T.startOf a ∧
          k + ∑ a, (c (some a) : ℝ) * MM.T.endOf a ≤ ∑ v ∈ I, MM.T.endOf v - B + (1 - a3) :=
  psi_window' MM

end Circle.S5
