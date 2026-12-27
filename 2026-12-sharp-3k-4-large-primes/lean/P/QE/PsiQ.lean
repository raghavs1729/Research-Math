import P.S5.PsiWinD
import P.S5.PsiNonzero

/-!
# QE/PsiQ — the exponent window of the Pfaffians of `ω̃ = z^{Kmax} ι_x τ_z`, for any trio with
`LiftAvoid`

The window part of `Circle.S5.psi_window'` (P/S5/PsiWindow.lean on the Theorem A side) uses only the
field `liftAvoid` of `MatchedMinimum`. Here it is stated for any trio `T` with `T.LiftAvoid` (the quarter model
has this field), in polynomial form, for an arbitrary list `e` of `2r` indices:

`pf(ω̃_e) = (z − 1)^{r−1} G`, and every monomial `z^{c₀} x^c` of `G` satisfies, with `k = c₀ − r·Kmax`,
`−Σ_i b_{e i} ≤ k + Σ_a c_a b_a` and `k + Σ_a c_a e_a ≤ 1 − Σ_i e_{e i}`.

(With `I` the complement of the range of `e` this is the source's window `lem:w2-window`:
`Σ_I b − B ≤ k + β·b`, `k + β·e ≤ Σ_I e − B + (1 − Σ_v (e_v − b_v))`.)
-/

open Matrix Finset

noncomputable section

namespace Circle.QE

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- **the window of a principal Pfaffian of `ω̃`, divided by `(z − 1)^{r−1}`** -/
theorem psi_poly_window (T : Trio m₁ m₂ m₃) (hav : T.LiftAvoid) (r : ℕ)
    (e : Fin (2 * r) → Idx m₁ m₂ m₃) :
    ∃ G : SZ m₁ m₂ m₃, pf ((omegaPoly T).submatrix e e) = (MvPolynomial.X none - 1) ^ (r - 1) * G ∧
      ∀ c ∈ G.support,
        -∑ i, T.startOf (e i) ≤ ((c none : ℝ) - (kMax T).toNat * r) + ∑ a, (c (some a) : ℝ) * T.startOf a ∧
        ((c none : ℝ) - (kMax T).toNat * r) + ∑ a, (c (some a) : ℝ) * T.endOf a ≤ 1 - ∑ i, T.endOf (e i) := by
  classical
  set P := pf ((omegaPoly T).submatrix e e)
  obtain ⟨G, hG⟩ := pow_dvd_pf_omegaPoly T e
  refine ⟨G, hG, fun c hc => ?_⟩
  set n := (kMax T).toNat
  have hn : (n : ℝ) = (kMax T : ℝ) := by
    have := Int.toNat_of_nonneg (kMax_nonneg T)
    exact_mod_cast this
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
    nsmul_eq_mul] at l1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at u1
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

end Circle.QE
