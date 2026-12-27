import P.S5.PsiEven
import P.S5.PfBridge
import P.Pfaffian.Square
import P.Circle.S5Statements

/-!
# S5/PsiNonzero — some coordinate `Ψ_I` is nonzero (third conjunct of `psi_window`, B5.6)

graphroots.md l.24–27: "It is nonzero". `ω = ι_x τ_z` is alternating of rank `2r`
(`twoR_eq_two_mul`); it has an invertible principal block of order `2r`
(`exists_principal_minor_ne_zero`); taking `I` the complement of its indices, the matrix in `psiCoord` is
that block reindexed by a permutation, so `Pf² = det ≠ 0` (`Matrix.pf_sq`, `pfDef_eq_pf`), and
`z − 1 ≠ 0`.
-/

open Matrix Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

theorem omegaGen_alt (T : Trio m₁ m₂ m₃) :
    (∀ v, omegaGen T v v = 0) ∧ ∀ v w, omegaGen T w v = -omegaGen T v w :=
  contract_altExtend_alt _ _

theorem genPt_none_sub_one_ne_zero : (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) - 1 ≠ 0 := by
  intro h
  have h' : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
      (MvPolynomial.X none - MvPolynomial.C 1) = 0 := by
    rw [map_sub, MvPolynomial.C_1, map_one]
    exact h
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h'
  have := congrArg (MvPolynomial.eval (fun _ => (0 : ℂ))) h'
  simp at this

/-- **some `Ψ_I` is nonzero** -/
theorem exists_psiCoord_ne_zero (T : Trio m₁ m₂ m₃) :
    ∃ I : Finset (Idx m₁ m₂ m₃), ∃ hI : Iᶜ.card = 2 * (twoR T / 2),
      psiCoord T (twoR T / 2) I hI ≠ 0 := by
  classical
  set r := twoR T / 2
  set ω := omegaGen T
  have hrank : ω.rank = 2 * r := twoR_eq_two_mul T
  obtain ⟨a, ha, hdet⟩ := exists_principal_minor_ne_zero ω (omegaGen_alt T).2
  -- reindex to `Fin (2 r)`
  set a2 : Fin (2 * r) → Idx m₁ m₂ m₃ := a ∘ Fin.cast hrank.symm
  have ha2 : Function.Injective a2 := ha.comp (Fin.cast_injective _)
  have hdet2 : (ω.submatrix a2 a2).det ≠ 0 := by
    have : ω.submatrix a2 a2 = (ω.submatrix a a).submatrix (finCongr hrank.symm) (finCongr hrank.symm) := by
      ext i j; simp [a2]
    rw [this, det_submatrix_equiv_self]
    exact hdet
  set I : Finset (Idx m₁ m₂ m₃) := (univ.image a2)ᶜ
  have hmem : ∀ v, v ∈ Iᶜ ↔ ∃ k, a2 k = v := by
    intro v; simp [I]
  have hI : Iᶜ.card = 2 * r := by
    simp only [I, compl_compl]
    rw [card_image_of_injective _ ha2, card_univ, Fintype.card_fin]
  refine ⟨I, hI, ?_⟩
  -- the bijection `Fin (2r) ≃ Iᶜ` given by `a2`
  let aE : Fin (2 * r) ≃ (Iᶜ : Finset (Idx m₁ m₂ m₃)) :=
    Equiv.ofBijective (fun k => ⟨a2 k, (hmem _).mpr ⟨k, rfl⟩⟩) ⟨fun k l h => ha2 (by
      simpa using congrArg Subtype.val h), fun v => by
        obtain ⟨k, hk⟩ := (hmem v.1).mp v.2
        exact ⟨k, Subtype.ext hk⟩⟩
  let σ : Fin (2 * r) ≃ Fin (2 * r) := (finCongr hI.symm).trans (Iᶜ.equivFin.symm.trans aE.symm)
  have hσ : ∀ k, a2 (σ k) = (Iᶜ.equivFin.symm (k.cast hI.symm) : Idx m₁ m₂ m₃) := by
    intro k
    have : aE (σ k) = Iᶜ.equivFin.symm (k.cast hI.symm) := by
      simp [σ, finCongr_apply]
    rw [← this]
    rfl
  set M' : Matrix (Fin (2 * r)) (Fin (2 * r)) (Kzx m₁ m₂ m₃) := fun k l =>
    omegaGen T (Iᶜ.equivFin.symm (k.cast hI.symm)) (Iᶜ.equivFin.symm (l.cast hI.symm))
  have hM' : M' = (ω.submatrix a2 a2).submatrix σ σ := by
    ext k l; simp only [M', submatrix_apply, hσ]; rfl
  have hdetM : M'.det ≠ 0 := by rw [hM', det_submatrix_equiv_self]; exact hdet2
  have halt : M'.IsAltMat :=
    ⟨fun k => (omegaGen_alt T).1 _, fun k l => (omegaGen_alt T).2 _ _⟩
  have hpf : pfDef r M' ≠ 0 := by
    rw [pfDef_eq_pf r M' halt]
    intro h0
    apply hdetM
    rw [← Matrix.pf_sq halt, h0]
    ring
  show pfDef r M' / ((genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) - 1) ^ (r - 1) ≠ 0
  exact div_ne_zero hpf (pow_ne_zero _ genPt_none_sub_one_ne_zero)

end Circle.S5
