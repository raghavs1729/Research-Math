import P.QD.NormBridge

/-!
# QD/NormC — Q30 in corrected form (`NormEstimateC`), and the field `cover`, Q31's norm count from it

**Statement finding (Q30, `quarter_normEstimate`).** the original hypothesis is `L ∣ N(c)^b` for SOME polynomial
spanning family `Y` of `𝒰` (`SpansWith`, `DividesPow`). That is too weak: with `Y_j = f·Z_j` (`f` a polynomial in
`x`) the norm is `f^{|Δ|} N_Z(c)`, so `L = f^{|Δ|}` satisfies the hypothesis with `w(L) = |Δ| w(f)` as large as one
likes (`QD/Q30False`: the original statement contradicts every active orbit). The source (`w3-norm.tex`,
`lem:w3-norm`) uses the specific family `Z_κ` of contractions of a primitive Plücker vector of `𝒰`, for which
`L ∣ (∏_{λ∈Δ} λ(Z))^b` is equivalent to `L ∣ N(Y)^b` for every polynomial kernel field `Y` with values in `𝒰`
(proof of `lem:w3-norm`, "Divisibility": Cramer's rule at each prime; conversely, specialize `γ`). The corrected
form `NormEstimateC` takes this single-field hypothesis; exact difference: `∃ Y spanning, L ∣ N_Y(c)^b` replaced by
`∀ quarter fields Y, L ∣ N(Y)^b`. It is exactly what its consumers supply (`prop:w3-mixed`, `prop:w3-sep` (b)).

* `NormEstimateC` — corrected Q30.
* `normCount2_of_C : NormEstimateC → QuarterTangentEInput → QuarterNormCount2`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- **Q30, corrected**: `L` primitive with `L(1,·) ≢ 0` on `E`, dividing `N(Y)^b` for every quarter field `Y`,
has `w(L) ≤ b a` -/
def NormEstimateC : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, LaurentPrimitive L → aeval genE (atOne L) ≠ 0 →
    ∀ b : ℕ, (∀ Y, QField QM ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) → L ∣ P ^ b) →
    width QM.T 1 L ≤ b * QM.T.A.mass

/-- Q30 implies the corrected one (it is stronger: its hypothesis is weaker) -/
theorem normEstimateC_of_planner (hN : NormEstimateInput) : NormEstimateC := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ L hL hLE b hdiv
  obtain ⟨r, Y, hspan, hYQ⟩ := exists_span_family QM ED Δ
  exact hN QA.quarterUnitaryRankBound QM S3 ED Δ hΔ Y hspan L hL hLE b (dividesPow_of hΔ Y hYQ L b hdiv)

/-- **`QuarterNormCount2` from the corrected Q30** (`b = 2`) and the quarter form of B4.7 (d) -/
theorem normCount2_of_C (hN : NormEstimateC) (hE : QuarterTangentEInput) : QuarterNormCount2 := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ L hL0 hfac hdiv
  have hLp : LaurentPrimitive L := laurentPrimitive_of_fac fun p hp hpL => (hfac p hp hpL).1
  have hLE : aeval genE (atOne L) ≠ 0 := aeval_genE_ne_zero_of_fac hL0 fun p hp hpL =>
    hE QM S3 ED Δ hΔ p hp (laurentPrimitive_of_fac fun q hq hqp => (hfac q hq (hqp.trans hpL)).1)
      (hfac p hp hpL).1 (hfac p hp hpL).2
  have hw := hN QM S3 ED Δ hΔ L hLp hLE 2 hdiv
  rw [QM.massA] at hw
  norm_num at hw
  linarith

end Circle.QD
