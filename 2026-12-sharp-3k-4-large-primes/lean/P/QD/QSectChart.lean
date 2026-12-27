import P.QC.QC2Resp
import P.QC.QC2Polar

/-!
# QD/QSectChart — S4: the trace-zero part of `𝒰` has regular sections with sums reducing to `0`

`traceZero ED Δ = {h ∈ H : λ_s(h) = 0 (s ∉ Δ), Σ_s 2 d_s λ_s(h) = 0}` (a subspace of `quarterU ED Δ`). By
`lem:w3-polar` (b) (`QC2.QuarterPolarB`) a regular section of `ℋ_𝒪` whose sums reduce to `r g`, `g ≠ 0`, has
`s · χ_{N−1}/δ → −2g`; on the span of `traceZero` the coefficient `χ_{N−1} = −δ Σ_s 2 d_s λ_s` vanishes. So `g = 0`
(`w3-norm.tex` l.91–93, in the form needed by `QSums.sums_vanish`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace Circle.QSect

variable {m₁ m₂ m₃ : ℕ}

local notation "Kz" => Kzx m₁ m₂ m₃

/-- the trace `Σ_s 2 d_s λ_s` -/
def trBar {T : Trio m₁ m₂ m₃} (ED : EigenData T) (h : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) : Kbar m₁ m₂ m₃ :=
  ∑ s, ((2 * ED.d s : ℕ) : Kbar m₁ m₂ m₃) * ED.lam s h

theorem toBar_add (h h' : Idx m₁ m₂ m₃ → Kz) : toBar (h + h') = toBar h + toBar h' := by
  funext a; simp [toBar]

theorem toBar_smul (c : Kz) (h : Idx m₁ m₂ m₃ → Kz) :
    toBar (c • h) = algebraMap Kz (Kbar m₁ m₂ m₃) c • toBar h := by
  funext a; simp [toBar]

/-- the trace-zero part of `𝒰` -/
def traceZero {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    Submodule Kz (Idx m₁ m₂ m₃ → Kz) where
  carrier := {h | h ∈ Hgen T ∧ (∀ s ∉ Δ, ED.lam s (toBar h) = 0) ∧ trBar ED (toBar h) = 0}
  add_mem' := by
    rintro h h' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨(Hgen T).add_mem h1 h1', fun s hs => ?_, ?_⟩
    · rw [toBar_add, map_add, h2 s hs, h2' s hs, add_zero]
    · simp only [trBar, toBar_add, map_add, mul_add, Finset.sum_add_distrib] at h3 h3' ⊢
      rw [h3, h3', add_zero]
  zero_mem' := by
    refine ⟨(Hgen T).zero_mem, fun s _ => ?_, ?_⟩
    · have : toBar (0 : Idx m₁ m₂ m₃ → Kz) = 0 := by funext a; simp [toBar]
      rw [this, map_zero]
    · have : toBar (0 : Idx m₁ m₂ m₃ → Kz) = 0 := by funext a; simp [toBar]
      simp [trBar, this]
  smul_mem' := by
    rintro c h ⟨h1, h2, h3⟩
    refine ⟨(Hgen T).smul_mem c h1, fun s hs => ?_, ?_⟩
    · rw [toBar_smul, map_smul, h2 s hs, smul_zero]
    · simp only [trBar, toBar_smul, map_smul, smul_eq_mul] at h3 ⊢
      calc _ = algebraMap Kz (Kbar m₁ m₂ m₃) c * ∑ s, ((2 * ED.d s : ℕ) : Kbar m₁ m₂ m₃) * ED.lam s (toBar h) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        _ = 0 := by rw [h3, mul_zero]

theorem traceZero_le {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    traceZero ED Δ ≤ Hgen T := fun _ h => h.1

theorem traceZero_le_quarterU {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    traceZero ED Δ ≤ quarterU ED Δ := fun _ h => Submodule.subset_span ⟨h.1, h.2.1⟩

/-- the trace vanishes on the `ℂ(s,v,t)`-span of the substituted fields of `traceZero` -/
theorem trΩ_zero {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n))
    (Y'' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (hY : Y'' ∈ Submodule.span (Kst m₁ m₂ m₃) (polarFields (traceZero ED Δ))) :
    ∑ s, ((2 * ED.d s : ℕ) : Ω m₁ m₂ m₃) * lamΩ ED s (fun a => φ (Y'' a)) = 0 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hYU, rfl⟩ := hx
    have e : (fun a => φ (subVecE Y a)) =
        fun a => κ (toBar (fun b => algebraMap _ (Kzx m₁ m₂ m₃) (Y b)) a) := by
      funext a; rw [toBar, κ_alg']; exact φ_subVecE _
    rw [e]
    simp only [lamΩ_bar]
    have := congrArg κ hYU.2.2
    simpa [trBar, map_sum, map_mul, map_natCast, map_ofNat] using this
  | zero => simp [lamΩ]
  | add x y _ _ hx hy =>
    have e : ∀ s, lamΩ ED s (fun a => φ ((x + y) a)) =
        lamΩ ED s (fun a => φ (x a)) + lamΩ ED s (fun a => φ (y a)) := by
      intro s; simp [lamΩ, add_mul, Finset.sum_add_distrib]
    simp only [e, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    have e : ∀ s, lamΩ ED s (fun a => φ ((c • x) a)) = φ c * lamΩ ED s (fun a => φ (x a)) := by
      intro s; simp only [lamΩ, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
    simp only [e]
    calc _ = φ c * ∑ s, ((2 * ED.d s : ℕ) : Ω m₁ m₂ m₃) * lamΩ ED s (fun a => φ (x a)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      _ = 0 := by rw [hx, mul_zero]

theorem regRed_zero_left {g : Kvt m₁ m₂ m₃} (h : RegRed (0 : Kst m₁ m₂ m₃) g) : g = 0 := by
  obtain ⟨N, D, hD, e1, e2⟩ := h
  rw [zero_mul] at e1
  have hN : N = 0 := by
    have := (IsFractionRing.injective (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃))
      (e1.symm.trans (map_zero _).symm)
    exact this
  rw [hN, map_zero, map_zero] at e2
  rcases mul_eq_zero.1 e2 with h | h
  · exact h
  · exact absurd ((IsFractionRing.injective _ (Kvt m₁ m₂ m₃)) (h.trans (map_zero _).symm)) hD

/-- **S4**: regular sections of the trace-zero part have list sums reducing to `0` -/
theorem sums_traceZero (hb : QC2.QuarterPolarB) (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T)
    (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) :
    ∀ Y', RegSecE (traceZero ED Δ) Y' → ∀ l, RegRed (usumE Y' l) 0 := by
  classical
  intro Y' hY
  obtain ⟨g, hg⟩ := QC2.polar_i_QM QM SD _ (traceZero_le ED Δ) Y' hY
  by_cases hg0 : g = 0
  · intro l; have := hg l; rwa [hg0, mul_zero] at this
  exfalso
  obtain ⟨J, hJ, hdet, hJ2, hcoef, -⟩ := hb QM SD Y' (QC2.regSecE_mono (traceZero_le ED Δ) hY) g hg0 hg
  have hJr : J.card = (omegaGen QM.T).rank := by rw [hJ, rank_chart]
  set yh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (Y' a) with hyh
  set xh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (xsE a) with hxh
  obtain ⟨hyW, -⟩ := span_facts ED (traceZero ED Δ) (traceZero_le ED Δ) Y' hY.1
  have hxW : xh ∈ Wsp QM.T := x_mem_Wsp QM.T
  set a : Fin ED.n → Ω m₁ m₂ m₃ := fun s => lamΩ ED s yh with ha
  set δ : Ω m₁ m₂ m₃ := φ (omJ QM.T J).det with hδ
  have hδ' : δ = (Matrix.of fun a b : J => κz (omegaGen QM.T a.1 b.1)).det := by
    rw [hδ, RingHom.map_det]; congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, omJ, κz_apply, iota_omega]
  set P : Polynomial (Ω m₁ m₂ m₃) := ∏ s, (Polynomial.X - Polynomial.C (a s)) ^ (2 * ED.d s) with hP
  have hchi : (chiE QM.T Y' J).map φ = Polynomial.C δ * P := by
    apply Polynomial.funext
    intro μ
    have hw : (fun c => μ * xh c + (-1) * yh c) ∈ Wsp QM.T := by
      have : (fun c => μ * xh c + (-1) * yh c) = μ • xh + (-1 : Ω m₁ m₂ m₃) • yh := rfl
      rw [this]; exact (Wsp QM.T).add_mem ((Wsp QM.T).smul_mem _ hxW) ((Wsp QM.T).smul_mem _ hyW)
    have hf := factorΩ QM.T ED J hJr _ hw
    rw [← hδ'] at hf
    have hlam : ∀ s, lamΩ ED s (fun c => μ * xh c + (-1) * yh c) = μ - a s := by
      intro s; rw [lamΩ_lin, lamΩ_x]; simp [a]; ring
    simp only [hlam] at hf
    rw [Polynomial.eval_mul, Polynomial.eval_C, hP, Polynomial.eval_prod]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hf, chiE, Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
    congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp only [contract, map_sum, map_mul, tauZ_map, ← zΩ_eq]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [xh, yh]; ring
  have hmon : ∀ s ∈ (Finset.univ : Finset (Fin ED.n)),
      ((Polynomial.X - Polynomial.C (a s)) ^ (2 * ED.d s)).Monic :=
    fun s _ => (Polynomial.monic_X_sub_C _).pow _
  have hdegP : P.natDegree = J.card := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ hmon]
    simp only [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [hJr, ← ED.sum_d]
  have hΛ := trΩ_zero ED Δ Y' hY.1
  have hnext : P.nextCoeff = 0 := by
    rw [hP, Polynomial.Monic.nextCoeff_prod _ _ hmon]
    simp only [(Polynomial.monic_X_sub_C _).nextCoeff_pow, Polynomial.nextCoeff_X_sub_C, nsmul_eq_mul]
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    rw [← hΛ]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hc0 : (chiE QM.T Y' J).coeff (J.card - 1) = 0 := by
    apply φ.injective
    rw [map_zero, ← Polynomial.coeff_map, hchi, Polynomial.coeff_C_mul]
    have : P.coeff (J.card - 1) = P.nextCoeff := by
      rw [Polynomial.nextCoeff, if_neg (by omega), hdegP]
    rw [this, hnext, mul_zero]
  have h1 := hcoef (J.card - 1) (by omega)
  rw [hc0, mul_zero, zero_div] at h1
  have hr : (Polynomial.X ^ (J.card - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
      Polynomial (Kvt m₁ m₂ m₃)).coeff (J.card - 1) = -(2 * g) := by
    have e : J.card - 1 = 1 + (J.card - 2) := by omega
    rw [e, mul_comm, Polynomial.coeff_mul_X_pow]
    have e2 : (Polynomial.X - Polynomial.C g) ^ 2 =
        Polynomial.X ^ 2 + Polynomial.C (-(2 * g)) * Polynomial.X + Polynomial.C (g ^ 2) := by
      simp only [map_neg, map_mul, map_pow, Polynomial.C_ofNat]; ring
    rw [e2]
    have e3 : (Polynomial.C (g ^ 2) : Polynomial (Kvt m₁ m₂ m₃)).coeff 1 = 0 := by
      rw [Polynomial.coeff_C]; simp
    rw [Polynomial.coeff_add, Polynomial.coeff_add, e3, Polynomial.coeff_C_mul, Polynomial.coeff_X_one]
    simp [Polynomial.coeff_X_pow]
  rw [hr] at h1
  have := regRed_zero_left h1
  apply hg0
  have h2 : (2 : Kvt m₁ m₂ m₃) ≠ 0 := two_ne_zero
  rcases mul_eq_zero.1 (neg_eq_zero.1 this) with h | h
  · exact absurd h h2
  · exact h

end Circle.QSect
