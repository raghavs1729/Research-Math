import P.QD.NormC
import P.QD.Count

/-!
# QD/Norm — Q30 (`quarter_normEstimate`) from the specialized count of `lem:w3-norm`

Source: `w3-norm.tex` `lem:w3-norm`. For `0 < ε < η₀` and large `Q`, with the section `Y` of `lem:w3-section` (c)
(Q29), `L̂ = L(T^Q, G^t p)` and `N = ∏_{λ∈Δ} λ(Y)`, at a generic `p₀`:
(i) `L̂ ∣ N^b` with a cofactor regular at the zeros of `L̂(·, p₀)` ("Divisibility", denominators in `T` only);
(ii) `L̂(·, p₀)` has `Q w(L)` zeros in `ℂ^×` ("Zeros of `L̂`": extreme exponents; no constant points);
(iii) `N(·, p₀)` has at most `aQ + d k_Q + O_ε(1)` poles on `ℙ¹` ("Poles of `N`").
Then `Q w(L) ≤ b (aQ + dεQ + O_ε(1))`; divide by `Q`, let `Q → ∞`, then `ε → 0`.

`NormSpecInput` is (i)–(iii) after specialization: for every small `ε` a constant `C` and arbitrarily large `Q` with a
polynomial `f` (`L̂(·, p₀)` times a power of `T`, so `deg f` = number of zeros in `ℂ^×`), a rational function `g`
(`N(·, p₀)`) and a cofactor `h` with `g^b = f h`, `h` regular at the roots of `f`, `Q w(L) ≤ deg f + C` and
`ratDeg g ≤ aQ + |Δ| ε Q + C`. Proved here: the zero count (`natDegree_le_of_dvd_pow`) and the two limits
(`le_of_forall_eps`), hence Q30 in its corrected form (`normEstimate_of_spec : NormSpecInput → NormEstimateC`;
form is false, `QD/NormC`, `QD/Q30False`). The hypothesis on `L` is the corrected one: `L ∣ N(Y)^b` for
every quarter field `Y`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- **named input**: the specialized count of `lem:w3-norm` (steps Divisibility, Zeros of `L̂`, Poles of `N`, with
the section of `lem:w3-section` (c), at a generic `p₀`) -/
def NormSpecInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, LaurentPrimitive L → aeval genE (atOne L) ≠ 0 →
    ∀ b : ℕ, (∀ Y, QField QM ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) → L ∣ P ^ b) →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ C : ℝ, ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧
      ∃ (f : Polynomial ℂ) (g h : RatFunc ℂ), f ≠ 0 ∧ g ≠ 0 ∧
        g ^ b = algebraMap (Polynomial ℂ) (RatFunc ℂ) f * h ∧
        (∀ ξ, f.IsRoot ξ → h.denom.eval ξ ≠ 0) ∧
        (Q : ℝ) * width QM.T 1 L ≤ f.natDegree + C ∧
        (ratDeg g : ℝ) ≤ QM.T.A.mass * Q + Δ.card * ε * Q + C

/-- **Q30, corrected form** (`NormEstimateC`), from the specialized count -/
theorem normEstimate_of_spec (hS : NormSpecInput) : NormEstimateC := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ L hL hLE b hdiv
  obtain ⟨η, hη, h⟩ := hS QM S3 ED Δ hΔ L hL hLE b hdiv
  refine le_of_forall_eps (d := (Δ.card : ℝ)) (Nat.cast_nonneg b) (Nat.cast_nonneg _) hη fun ε hε hεη => ?_
  obtain ⟨C, hC⟩ := h ε hε hεη
  refine ⟨b * C + C, fun Q₀ => ?_⟩
  obtain ⟨Q, hQ, hQ0, f, g, k, hf, hg, hfgh, hreg, hz, hp⟩ := hC Q₀
  refine ⟨Q, hQ, hQ0, ?_⟩
  have h1 : (f.natDegree : ℝ) ≤ b * (ratDeg g : ℝ) := by
    have := (natDegree_le_of_dvd_pow hf hg b hfgh hreg).trans
      (Nat.mul_le_mul_left b (natDegree_num_le_ratDeg g))
    exact_mod_cast this
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h2 : (b : ℝ) * ratDeg g ≤ b * (QM.T.A.mass * Q + Δ.card * ε * Q + C) :=
    mul_le_mul_of_nonneg_left hp hb
  nlinarith

end Circle.QD
