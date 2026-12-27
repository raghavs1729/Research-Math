import P.QD.QSectChain

/-!
# QD/BQCover — the quarter cover (`QD3.CoverFieldP`) from the corrected tangency input (no `qPolarE`)

The assembler's field `qPolarE` (`QD.QuarterPolarEInput`, with `qTangentGraph`, `qActiveGraph`) feeds
`QD3.cover_final_P` only through `QD.quarterTangentE_of … : QuarterTangentEInput`, which asks for every active `Δ`;
the old `QuarterPolarEInput` is refuted by padding / unsupported off the polar orbit (the cover argument, the quarter grid's
`QGPolarOrbit`). `coverP_of_C` (`P/QD/QSectChain.lean`) uses the tangency input only at `Δ = galOrbit ED i₀`
(`i₀` polar, `d_{i₀} = 1`, all `d ≥ 1`), where the polar pair `S3.PolarAt QM.T SD.Rsp (quarterU ED Δ)` holds
(`polar_i_QM` and `QuarterResponse`, as in `QC2.quarter_fi1Div`).

* `TangentEPD`: the body of `QD.QuarterTangentEInputPD` (`P/QD/QGSeedFinal.lean`), copied
  verbatim, so `QD.quarterTangentEPD_proved` (no named inputs) is accepted as it is;
* `polarAt_orbit : QC2.QuarterResponse → (polar pair at the polar orbit)`;
* `coverP_of_CPD` (`coverP_of_C` with `hE` in the PD form, proof copied) and **`cover_final_PD`** = the section argument's
  `cover_final_P` with `(hE : QuarterTangentEInput)` replaced by `(hR : QC2.QuarterResponse) (hE : TangentEPD)`.
Assembler: `cover_final_PD degU0_A quarterPolarB … response_A QD.quarterTangentEPD_proved (scalar)` replaces
`coverP_A`; the fields `qPolarE`, `qTangentGraph`, `qActiveGraph` are then not used by the cover.
-/

open MvPolynomial

noncomputable section

namespace Circle.BQC

open QD3 QD QD2 QC S45 LaurentPolynomial Circle.QSect

variable {m₁ m₂ m₃ : ℕ}

/-- the body of `QD.QuarterTangentEInputPD` (verbatim) -/
def TangentEPD : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) → IsQuarterActive QM S3 ED Δ →
    _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ) →
    ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D → LaurentPrimitive D → (∃ a, some a ∈ D.vars) →
      S45.Tangent ED Δ D → MvPolynomial.aeval genE (atOne D) ≠ 0

/-- **the polar pair at the polar orbit** (as in `quarter_fi1Div`) -/
theorem polarAt_orbit (hR : QC2.QuarterResponse) {QM : QuarterModel m₁ m₂ m₃} (SD : S3Data QM.T)
    (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hd1 : ED.d i₀ = 1)
    (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀) :
    _root_.S3.PolarAt QM.T SD.Rsp (quarterU ED (QC2.galOrbit ED i₀)) :=
  ⟨QC2.polar_i_QM QM SD _ (QC2.quarterU_le ED _), hR QM SD ED hd i₀ hd1 hpol⟩

/-- `coverP_of_C` with the tangency input in the PD form -/
theorem coverP_of_CPD (hN : NormEstimateCP) (hR : QC2.QuarterResponse) (hE : TangentEPD)
    (hS : QuarterScalarTInput) : CoverFieldP := by
  intro m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ
  have hP := polarAt_orbit hR S3 ED hd i₀ hd1 hpol
  obtain ⟨q⟩ := hS QM S3 ED (QC2.galOrbit ED i₀) hΔ
  obtain ⟨L, hL, hfac, hdiv⟩ := q.Λ_prop
  have hLp : LaurentPrimitive L := laurentPrimitive_of_fac fun p hp hpL => (hfac p hp hpL).1
  have hLE : aeval genE (atOne L) ≠ 0 := aeval_genE_ne_zero_of_fac (ne_zero_of_laurentPrimitive hLp)
    fun p hp hpL => hE QM S3 ED (QC2.galOrbit ED i₀) hd hΔ hP p hp
      (laurentPrimitive_of_fac fun q hq hqp => (hfac q hq (hqp.trans hpL)).1) (hfac p hp hpL).1
      (hfac p hp hpL).2
  have hw := hN QM S3 ED hd i₀ hd1 hpol hΔ L hLp hLE 1 fun Y hY P hP => by rw [pow_one]; exact hdiv Y hY P hP
  rw [QM.massA, Nat.cast_one, one_mul] at hw
  have hW : width QM.T q.ss.d q.𝒟 ≤ 1 / 4 := by
    rw [width_of_norm QM.T q.ss.hd (ne_zero_of_laurentPrimitive hLp) q.𝒟_ne one_ne_zero
      (by rw [hL, C_1, one_mul])]
    exact hw
  obtain ⟨cd, hcd⟩ := quarterCover_of_source S3 q.ss ⟨q.𝒟, q.𝒟_ne, q.𝒟_fac, hW⟩
  exact ⟨⟨cd, hcd⟩⟩

/-- **the quarter cover, end to end, with the corrected tangency input** (`cover_final_P` with `hE` in the
PD form and the polar pair from `QuarterResponse`) -/
theorem cover_final_PD (hdeg : QBun.QuarterDegU0) (hb : QC2.QuarterPolarB)
    (h22 : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), QC.QuarterGroupInput QM)
    (hN : QuarterNormPolyInput) (hZ : QuarterPolesZeroInf) (hPS : QuarterPolesSimple)
    (hR : QC2.QuarterResponse) (hE : TangentEPD) (hS : QD.QuarterScalarTInput) : CoverFieldP :=
  coverP_of_CPD (normEstimateP_of_spec (normSpecP_of_Z (normSpecZP_of_section
    (quarterSectionNormInputP_of_some (q29SomeP_of_split (Circle.QSect.quarterSectionY0P_of hdeg hb h22)
      (quarterTranslates_of quarterTranslatesGalois quarterTranslatesForm)) (polesInput_of_split hN hZ hPS))
    noConstantPointS))) hR hE hS

end Circle.BQC
