import P.QD.BQCover
import P.QD.QGScalarPre

/-!
# Circle/Assemble/QCoverPolar — the quarter cover with the scalar input asked only at polar orbits

`BQC.coverP_of_CPD` reads `QuarterScalarTInput` only at `Δ = galOrbit ED i₀` (all `d ≥ 1`, `d_{i₀} = 1`,
`i₀` polar). `QuarterScalarTInputP` asks it exactly there; `coverP_of_CPDP`, `cover_final_PDP` are the two theorems
copied with that one hypothesis replaced (bodies unchanged but for the instantiation). `scalarT_of_pre_at`: the quarter grid's
`quarterScalarT_of_pre` / `quarterScalarT_of` body at one orbit.
-/

noncomputable section

namespace Circle.QD

open MvPolynomial
open S45 S45.Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- `q_scalarSource_of` (copied) with the factors exposed: `ss.F = src.F` -/
theorem q_scalarSource_ofF (src : QSepSource QM S3 ED Δ Dx) (ex : QSepExtra src) :
    ∃ ss : ScalarSource' QM.T S3.f, ss.F = src.F ∧ ss.d = src.d ∧
      (∀ p, Irreducible p → p ∣ ss.A' * ss.B →
        p ∣ src.Num * src.Den ∧ InvolvesX p ∧ ∀ i, ¬ p ∣ src.F i) ∧ ss.A' * ss.B ≠ 0 := by
  obtain ⟨A', B, g₁, g₂, h1, h2, hg₁, hg₂, hA', hB⟩ := q_exists_AB src ex
  have hNum0 : src.Num ≠ 0 := fun h => ex.chart_num (by rw [h, atOne_zero_s])
  have hN1 : ex.Num₁ ≠ 0 := fun h => hNum0 (by rw [ex.mult, h, mul_zero])
  have hA'0 : A' ≠ 0 := fun h => hN1 (by rw [h1, h, mul_zero])
  have hB0 : B ≠ 0 := fun h => src.Den_ne (by rw [h2, h, mul_zero])
  obtain ⟨c₁, hc₁⟩ := atOne_of_vars hg₁
  obtain ⟨c₂, hc₂⟩ := atOne_of_vars hg₂
  have hB1 : atOne B ≠ 0 := by rw [atOne_eq_atVal]; exact atVal_ne_of_factors hB0 hB 1
  -- the chart at `w = 1`
  obtain ⟨c₀, hc₀, hch⟩ := ex.chart
  rw [ex.mult, h1, h2] at hch
  simp only [atOne_mul_s] at hch
  rw [hc₁, hc₂] at hch
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl
    apply ex.chart_num
    rw [ex.mult, h1]; simp only [atOne_mul_s]; rw [hc₁, C_0, zero_mul, mul_zero]
  have hc₂0 : c₂ ≠ 0 := by
    rintro rfl
    apply ex.chart_den
    rw [h2]; simp only [atOne_mul_s]; rw [hc₂, C_0, zero_mul]
  have hat : atOne ((∏ l, src.F l) * A') = C (c₀ * c₂ / c₁) * (∏ l, uPoly l) * atOne B := by
    rw [atOne_mul_s]
    have hC1 : (C c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) ≠ 0 := C_ne_zero.2 hc₁0
    apply mul_left_cancel₀ hC1
    have e : (C c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) * C (c₀ * c₂ / c₁) = C c₀ * C c₂ := by
      rw [← C_mul, ← C_mul]; congr 1; field_simp
    calc C c₁ * (atOne (∏ l, src.F l) * atOne A')
        = atOne (∏ l, src.F l) * (C c₁ * atOne A') := by ring
      _ = C c₀ * (∏ l, uPoly l) * (C c₂ * atOne B) := hch
      _ = (C c₁ * C (c₀ * c₂ / c₁)) * ((∏ l, uPoly l) * atOne B) := by rw [e]; ring
      _ = C c₁ * (C (c₀ * c₂ / c₁) * (∏ l, uPoly l) * atOne B) := by ring
  refine ⟨⟨src.d, src.hd, src.F, ex.F_irr, ex.F_dvd, ex.F_conj, ex.F_graph, A', B, hA'0, hB0,
    homogX_of_dvd hNum0 ex.hom_num (by rw [ex.mult, h1]; exact ⟨(∏ l, src.F l) * g₁, by ring⟩),
    homogX_of_dvd src.Den_ne ex.hom_den (by rw [h2]; exact dvd_mul_left _ _),
    fun p hp hpd => (hp.prime.dvd_or_dvd hpd).elim (hA' p hp) (hB p hp), hB1,
    ⟨c₀ * c₂ / c₁, div_ne_zero (mul_ne_zero hc₀ hc₂0) hc₁0, hat⟩⟩, rfl, rfl, fun p hp hpd => ?_, mul_ne_zero hA'0 hB0⟩
  have hNumF : ∀ i, src.F i ∣ src.Num := fun i => by
    rw [ex.mult]; exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  rcases hp.prime.dvd_or_dvd hpd with hpA | hpB
  · have hpN : p ∣ src.Num := by rw [ex.mult, h1]; exact (hpA.mul_left _).mul_left _
    refine ⟨hpN.mul_right _, hA' p hp hpA, fun i hpF => ?_⟩
    have hass := hp.associated_of_dvd (ex.F_irr i) hpF
    exact ex.mult_one i (by rw [h1]; exact hass.symm.dvd.trans (hpA.mul_left _))
  · have hpD : p ∣ src.Den := by rw [h2]; exact hpB.mul_left _
    refine ⟨hpD.mul_left _, hB p hp hpB, fun i hpF => ?_⟩
    have hass := hp.associated_of_dvd (ex.F_irr i) hpF
    exact src.cop (src.F i) (ex.F_irr i) (hNumF i) (hass.symm.dvd.trans hpD)

/-- `q_src_of_cover` (copied) with the factors exposed: `src.F = inp.F` -/
theorem q_src_of_coverF (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx)
    (inp : QSepCoverIn QM S3 ED Δ Dx) (ex : QSepExtraIn inp) :
    ∃ src : QSepSource QM S3 ED Δ Dx, src.F = inp.F ∧ Nonempty (QSepExtra src) := by
  obtain ⟨e, τ, hτw, hτc⟩ := q_exists_e_tau hΔ inp
  obtain ⟨Num, Den, hDen, hrat, hcop⟩ := q_exists_rep_sval hΔ hDx inp
  let src : QSepSource QM S3 ED Δ Dx := ⟨inp.s₀, inp.hs₀, inp.AF, inp.hS, inp.hi, inp.hii, inp.hiii,
    inp.d, inp.hd, inp.w, inp.hw, e, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, q_pol_of hΔ inp, inp.F,
    inp.sepA⟩
  obtain ⟨⟨Num₁, hmult, hmult1⟩, hhN, hhD, hcD, hcN, hch⟩ := ex.low Num Den hDen hrat hcop
  exact ⟨src, rfl, ⟨ex.F_irr, Num₁, hmult, hmult1, ex.F_dvd, ex.F_conj, ex.F_graph, hhN, hhD, hcD, hcN, hch⟩⟩

end Circle.QD

namespace Circle.BQC

open QD3 QD QD2 QC S45 LaurentPolynomial Circle.QSect
open MvPolynomial

variable {m₁ m₂ m₃ : ℕ}

/-- the scalar input at the polar orbits only -/
def QuarterScalarTInputP : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) → Nonempty (QuarterScalarT QM S3 ED (QC2.galOrbit ED i₀))

/-- `quarterScalarT_of_pre` at one orbit -/
theorem scalarT_of_pre_at {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    (pre : QSepCoverPre QM S3 ED Δ Dx) (ex : QSepExtraIn (pre.toIn hDx)) : Nonempty (QuarterScalarT QM S3 ED Δ) := by
  obtain ⟨src, ⟨ex'⟩⟩ := q_src_of_cover hΔ hDx (pre.toIn hDx) ex
  obtain ⟨ss, hd, hfac, h0⟩ := q_scalarSource_of src ex'
  obtain ⟨𝒟, h𝒟0, h𝒟f, hprim, htan, hdiv⟩ := q_sepBQ_of hΔ hDx src ss.A' ss.B h0 hfac
  refine ⟨⟨ss.toSource fun l => (S3.hf l).2.2.1, 𝒟, h𝒟0, h𝒟f, normDown ss.d 𝒟, ?_, ?_, ?_⟩⟩
  · exact coverSubst_normDown ss.hd 𝒟
  · intro p hp hpL
    rw [hd] at hpL
    exact ⟨involvesX_of_dvd_prim hp hprim hpL, htan p hp hpL⟩
  · intro Y hY P hP
    rw [hd]
    exact hdiv Y hY P hP

theorem coverP_of_CPDP (hN : NormEstimateCP) (hR : QC2.QuarterResponse) (hE : TangentEPD)
    (hS : QuarterScalarTInputP) : CoverFieldP := by
  intro m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ
  have hP := polarAt_orbit hR S3 ED hd i₀ hd1 hpol
  obtain ⟨q⟩ := hS QM S3 ED hd i₀ hd1 hpol hΔ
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

theorem cover_final_PDP (hdeg : QBun.QuarterDegU0) (hb : QC2.QuarterPolarB)
    (h22 : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), QC.QuarterGroupInput QM)
    (hN : QuarterNormPolyInput) (hZ : QuarterPolesZeroInf) (hPS : QuarterPolesSimple)
    (hR : QC2.QuarterResponse) (hE : TangentEPD) (hS : QuarterScalarTInputP) : CoverFieldP :=
  coverP_of_CPDP (normEstimateP_of_spec (normSpecP_of_Z (normSpecZP_of_section
    (quarterSectionNormInputP_of_some (q29SomeP_of_split (Circle.QSect.quarterSectionY0P_of hdeg hb h22)
      (quarterTranslates_of quarterTranslatesGalois quarterTranslatesForm)) (polesInput_of_split hN hZ hPS))
    noConstantPointS))) hR hE hS


/-- `scalarT_of_pre_at` with the factors exposed: `q.ss.F = (pre.toIn hDx).F` -/
theorem scalarT_of_pre_atF {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    (pre : QSepCoverPre QM S3 ED Δ Dx) (ex : QSepExtraIn (pre.toIn hDx)) :
    ∃ q : QuarterScalarT QM S3 ED Δ, q.ss.F = (pre.toIn hDx).F := by
  obtain ⟨src, hsrcF, ⟨ex'⟩⟩ := q_src_of_coverF hΔ hDx (pre.toIn hDx) ex
  obtain ⟨ss, hssF, hd, hfac, h0⟩ := q_scalarSource_ofF src ex'
  obtain ⟨𝒟, h𝒟0, h𝒟f, hprim, htan, hdiv⟩ := q_sepBQ_of hΔ hDx src ss.A' ss.B h0 hfac
  refine ⟨⟨ss.toSource fun l => (S3.hf l).2.2.1, 𝒟, h𝒟0, h𝒟f, normDown ss.d 𝒟, ?_, ?_, ?_⟩, ?_⟩
  · exact coverSubst_normDown ss.hd 𝒟
  · intro p hp hpL
    rw [hd] at hpL
    exact ⟨involvesX_of_dvd_prim hp hprim hpL, htan p hp hpL⟩
  · intro Y hY P hP
    rw [hd]
    exact hdiv Y hY P hP
  · show ss.F = _
    rw [hssF, hsrcF]

/-- `coverP_of_CPD` at one polar orbit for a GIVEN scalar `q`, exposing the cover's factors: `qc.cd.F = q.ss.F`
(the final step is `quarterCover_of_source`'s body, `ScalarData.coverData_le`, written out) -/
theorem coverP_at (hN : NormEstimateCP) (hR : QC2.QuarterResponse) (hE : TangentEPD)
    {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (i₀ : Fin ED.n) (hd1 : ED.d i₀ = 1) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀)
    (hΔ : IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀)) (q : QuarterScalarT QM S3 ED (QC2.galOrbit ED i₀)) :
    ∃ qc : QB.QCoverData QM.T S3.f, qc.cd.F = q.ss.F := by
  have hP := polarAt_orbit hR S3 ED hd i₀ hd1 hpol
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
  set sd := q.ss.toScalarData (s3_hf S3)
  have hWb : sd.WidthBy (· ≤ 1 / 4) := ⟨q.𝒟, q.𝒟_ne, q.𝒟_fac, hW⟩
  obtain ⟨𝒟', h0, hd', hw'⟩ := hWb
  have h := le_trans (sd.width_le h0 hd') hw'
  exact ⟨⟨sd.toCore.toData (1 / 2) (lt_of_le_of_lt h (by norm_num)), h⟩, rfl⟩

end Circle.BQC
