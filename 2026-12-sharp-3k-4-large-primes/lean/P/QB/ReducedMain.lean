import P.QB.GShiftD
import P.QB.Bridge

/-! # The width reduction at one quarter (Q39) -/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

lemma eq6Data_of (T : Trio m₁ m₂ m₃) (d : ℕ) (l : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (P : ℝ → Prop) (h : Eq6With T d l F P) :
    ∃ (n : ℕ) (D : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (e : Fin n → ℤ) (c : ℂ),
      Eq6Data T d l F P n D e c := by
  obtain ⟨n, D, e, c, hc, hD, hDD, hu, heq, hP⟩ := h
  exact ⟨n, D, e, c, ⟨hc, hD, hDD, hu, heq, hP⟩⟩

/-- **Q39** (`Circle.quarter_reduced`, same hypotheses), from `G_shift'`, `euler_G`, `linForm_irreducible`,
`width_mul`. -/
theorem quarter_reduced' (QM : QuarterModel m₁ m₂ m₃) (d : ℕ) (hd : 0 < d) (l : Fin 3)
    (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hF : OnlyList l F) (hFp : LaurentPrimitive F) (hFh : HomogX F)
    (hF0 : F ≠ 0) (h6 : Eq6With QM.T d l F (· ≤ 1 / 4)) (hWF : width QM.T d F ≤ 1 / 2) :
    InArc (dil d (QM.T.listSet l)) (1 / 2) := by
  obtain ⟨n, D, e, c, h6'⟩ := eq6Data_of _ _ _ _ _ h6
  obtain ⟨H, k, N, hk, hG⟩ :=
    RedCtx.G_shift' ⟨QM.T, d, hd, l, F, hF, hFp, hFh, hF0, n, D, e, c, h6', hWF⟩
  have hE := euler_G QM.T d l F hF hFp hFh hF0 D e c _ h6'
  -- `w^N F D = ℓ H`
  have hlin : X none ^ N * (F * Dprod D) = linForm l k * H := by
    rw [← hE, Finset.mul_sum, linForm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_filter] at hv
    rw [mul_left_comm, hG v hv.2]
    ring
  have hp : Prime (linForm l k) := (linForm_irreducible l k hk).prime
  have hD0 : Dprod D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (h6'.hD j).2.1.ne_zero
  have hdvd : linForm l k ∣ X none ^ N * (F * Dprod D) := ⟨H, hlin⟩
  rcases hp.dvd_or_dvd hdvd with h | h
  · exact absurd (hp.dvd_of_dvd_pow h) (linForm_not_dvd_X l k)
  · apply inArc_of_linForm QM.T d l k
    rcases hp.dvd_or_dvd h with h' | h'
    · exact (width_le_of_dvd QM.T d hF0 h').trans hWF
    · have h1 := width_le_of_dvd QM.T d hD0 h'
      have h2 : width QM.T d (Dprod D) ≤ 1 / 4 := h6'.hP
      linarith

end Circle.QB
