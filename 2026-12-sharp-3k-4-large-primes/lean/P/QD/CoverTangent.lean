import P.QD.NormC

/-!
# QD/CoverTangent — the field `cover` with the norm hypotheses in the source's form

`QD.cover_of` (`QD/Cover`) takes the descended norm `L` of the reduced product `𝒟` with the hypotheses of Q30
(primitive, `L(1,·) ≢ 0` on `E`, `L ∣ ∏_{λ∈Δ} λ(Z)` for a spanning family). The source (`w3-norm.tex`
`prop:w3-sep`, part (b)) gives instead: every factor of `𝒟`, hence of `L`, is tangent (`lem:w2-tangdiv`) and
`𝒟 ∣ ℓ(Y)`, so `L ∣ ∏_{λ∈Δ} λ(Y)` for every field `Y`. `QuarterScalarT` records exactly that, and
`cover_of_tangent` derives the field from it, Q30 and the quarter form of B4.7 (d) (`QuarterTangentEInput`),
using the bridge of `QD/NormBridge` (`laurentPrimitive_of_fac`, `aeval_genE_ne_zero_of_fac`,
`exists_span_family`, `dividesPow_of` with `k = 1`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- **the source-level scalar data at the quarter, with the source's part (b)**: section 4's `ScalarSource`,
a reduced product `𝒟` of the other factors, and its descended norm `L`, whose prime factors involve `x` and are
tangent, and which divides `∏_{λ∈Δ} λ(Y)` for every quarter field `Y` -/
structure QuarterScalarT (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) where
  ss : ScalarSource QM.T S3.f
  𝒟 : Pwx m₁ m₂ m₃
  𝒟_ne : 𝒟 ≠ 0
  𝒟_fac : ∀ p, Irreducible p → p ∣ ss.A' * ss.B → p ∣ 𝒟
  Λ_prop : ∃ L : Pwx m₁ m₂ m₃, coverSubst ss.d L = ∏ j : Fin ss.d, rot (zetaPow ss.d j) 𝒟 ∧
    (∀ p, Irreducible p → p ∣ L → (∃ a, some a ∈ p.vars) ∧ Tangent ED Δ p) ∧
    ∀ Y, QField QM ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) → L ∣ P

/-- **named input**: `QuarterScalarT` for every active orbit -/
def QuarterScalarTInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → Nonempty (QuarterScalarT QM S3 ED Δ)

/-- `QuarterScalarT` gives `QuarterScalar` (the hypotheses of Q30 for `L`) -/
theorem quarterScalar_of_tangent (hE : QuarterTangentEInput) (hS : QuarterScalarTInput) :
    QuarterScalarInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨q⟩ := hS QM S3 ED Δ hΔ
  obtain ⟨L, hL, hfac, hdiv⟩ := q.Λ_prop
  have hLp : LaurentPrimitive L := laurentPrimitive_of_fac fun p hp hpL => (hfac p hp hpL).1
  have hLE : aeval genE (atOne L) ≠ 0 := aeval_genE_ne_zero_of_fac (ne_zero_of_laurentPrimitive hLp)
    fun p hp hpL => hE QM S3 ED Δ hΔ p hp
      (laurentPrimitive_of_fac fun q hq hqp => (hfac q hq (hqp.trans hpL)).1) (hfac p hp hpL).1
      (hfac p hp hpL).2
  obtain ⟨r, Y, hspan, hYQ⟩ := exists_span_family QM ED Δ
  exact ⟨⟨q.ss, q.𝒟, q.𝒟_ne, q.𝒟_fac, ⟨L, hL, hLp, hLE, r, Y, hspan,
    dividesPow_of hΔ Y hYQ L 1 fun Y hY P hP => by rw [pow_one]; exact hdiv Y hY P hP⟩⟩⟩

/-- **Warning: the hypothesis `NormEstimateInput` (Q30) contradicts every active orbit (`QD/Q30False`); use the corrected form (`QD/NormC`).** See `cover_of_C`. -/
theorem cover_of_tangent (hN : NormEstimateInput) (hE : QuarterTangentEInput)
    (hS : QuarterScalarTInput) : CoverField :=
  cover_of hN (quarterScalar_of_tangent hE hS)

/-- **the field `cover`** from the corrected Q30 (`NormEstimateC`), the quarter form of B4.7 (d) and the
source-level scalar data (no spanning family needed: the source's part (b) gives `L ∣ N(Y)` for every field) -/
theorem cover_of_C (hN : NormEstimateC) (hE : QuarterTangentEInput) (hS : QuarterScalarTInput) :
    CoverField := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨q⟩ := hS QM S3 ED Δ hΔ
  obtain ⟨L, hL, hfac, hdiv⟩ := q.Λ_prop
  have hLp : LaurentPrimitive L := laurentPrimitive_of_fac fun p hp hpL => (hfac p hp hpL).1
  have hLE : aeval genE (atOne L) ≠ 0 := aeval_genE_ne_zero_of_fac (ne_zero_of_laurentPrimitive hLp)
    fun p hp hpL => hE QM S3 ED Δ hΔ p hp
      (laurentPrimitive_of_fac fun q hq hqp => (hfac q hq (hqp.trans hpL)).1) (hfac p hp hpL).1
      (hfac p hp hpL).2
  have hw := hN QM S3 ED Δ hΔ L hLp hLE 1 fun Y hY P hP => by rw [pow_one]; exact hdiv Y hY P hP
  rw [QM.massA, Nat.cast_one, one_mul] at hw
  have hW : width QM.T q.ss.d q.𝒟 ≤ 1 / 4 := by
    rw [width_of_norm QM.T q.ss.hd (ne_zero_of_laurentPrimitive hLp) q.𝒟_ne one_ne_zero
      (by rw [hL, C_1, one_mul])]
    exact hw
  obtain ⟨cd, hcd⟩ := quarterCover_of_source S3 q.ss ⟨q.𝒟, q.𝒟_ne, q.𝒟_fac, hW⟩
  exact ⟨⟨cd, hcd⟩⟩

end Circle.QD
