import P.S5.RankBridge
import P.S5.PsiWindow
import P.S5.PfPlucker
import P.S5.PfBridge
import P.S5.PsiWinC

/-!
# S5/KerSec1 — B5.9: the Pfaffians of `ω(T^Q, X(T))` from the window of `Ψ`

With `psiCoord_I · z^N = f_I` (B5.6, `psi_window'`), the principal Pfaffian of `T^{Q Kmax} ω(T^Q, X(T))`
on the complement of `I` satisfies
`Pf · (T^Q)^N = (T^Q)^{Kmax r} (T^Q − 1)^{r−1} f_I(T^Q, X(T))` in `ℂ[T]` (`pf_omegaT_identity`).
-/

open Polynomial Matrix Finset

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- the ordering of the complement of `I` used by `psiCoord` -/
def compEmb (I : Finset (Idx m₁ m₂ m₃)) {r : ℕ} (hI : Iᶜ.card = 2 * r) : Fin (2 * r) → Idx m₁ m₂ m₃ :=
  fun k => (Iᶜ.equivFin.symm (k.cast hI.symm) : Idx m₁ m₂ m₃)

theorem compEmb_injective (I : Finset (Idx m₁ m₂ m₃)) {r : ℕ} (hI : Iᶜ.card = 2 * r) :
    Function.Injective (compEmb I hI) := by
  intro k l h
  have := Subtype.ext h
  simpa [compEmb, Fin.cast_inj] using Iᶜ.equivFin.symm.injective this

theorem compEmb_mem (I : Finset (Idx m₁ m₂ m₃)) {r : ℕ} (hI : Iᶜ.card = 2 * r) (k : Fin (2 * r)) :
    compEmb I hI k ∈ Iᶜ := (Iᶜ.equivFin.symm (k.cast hI.symm)).2

/-- **the identity behind `Σ = T^{b*} Ψ(T^Q, X(T))`** -/
theorem pf_omegaT_identity (T : Trio m₁ m₂ m₃) (r : ℕ) (I : Finset (Idx m₁ m₂ m₃))
    (hI : Iᶜ.card = 2 * r) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (N : ℕ)
    (hf : psiCoord T r I hI * genPt (none : ZX m₁ m₂ m₃) ^ N = algebraMap _ _ f)
    (Q : ℕ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) :
    pf ((omegaT T Q Xf).submatrix (compEmb I hI) (compEmb I hI)) * (X ^ Q) ^ N =
      (X ^ Q) ^ ((kMax T).toNat * r) * (X ^ Q - 1) ^ (r - 1) *
        MvPolynomial.aeval (R := ℂ) (fun o => Option.elim o (X ^ Q) Xf) f := by
  set z : Kzx m₁ m₂ m₃ := genPt (none : ZX m₁ m₂ m₃)
  set e' := compEmb I hI
  have hz1 : z - 1 ≠ 0 := genPt_none_sub_one_ne_zero
  have hskew : ((omegaGen T).submatrix e' e').IsAltMat :=
    ⟨fun k => (omegaGen_alt T).1 _, fun k l => (omegaGen_alt T).2 _ _⟩
  -- in `ℂ[z, x]`
  have h1 : pf ((omegaPoly T).submatrix e' e') * MvPolynomial.X none ^ N =
      MvPolynomial.X none ^ ((kMax T).toNat * r) * (MvPolynomial.X none - 1) ^ (r - 1) * f := by
    apply IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
    have hX : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (MvPolynomial.X none) = z := rfl
    simp only [map_mul, map_pow, map_sub, map_one, hX]
    have hpf : algebraMap _ (Kzx m₁ m₂ m₃) (pf ((omegaPoly T).submatrix e' e')) =
        (z ^ (kMax T).toNat) ^ r * pf ((omegaGen T).submatrix e' e') := by
      rw [← pf_map, ← Matrix.submatrix_map, omegaPoly_map]
      have : ((z ^ (kMax T).toNat) • omegaGen T).submatrix e' e' =
          (z ^ (kMax T).toNat) • (omegaGen T).submatrix e' e' := by ext; simp
      rw [this, pf_smul]
      congr 2
      omega
    have hpsi : pf ((omegaGen T).submatrix e' e') = psiCoord T r I hI * (z - 1) ^ (r - 1) := by
      rw [psiCoord, ← pfDef_eq_pf r _ hskew, div_mul_cancel₀ _ (pow_ne_zero _ hz1)]
      rfl
    rw [hpf, hpsi, ← pow_mul, ← hf]
    ring
  -- apply `z ↦ T^Q, x ↦ X(T)`
  have h2 := congrArg (MvPolynomial.aeval (R := ℂ) (fun o => Option.elim o (X ^ Q) Xf)) h1
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Option.elim_none] at h2
  rw [← h2]
  congr 1
  have := pf_map (MvPolynomial.aeval (R := ℂ) (fun o => Option.elim o (X ^ Q) Xf)).toRingHom
    ((omegaPoly T).submatrix e' e')
  rw [← Matrix.submatrix_map] at this
  exact this

end Circle.S5c
