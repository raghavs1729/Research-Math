import P.QD.CPRational

/-!
# QD/CPTrack — the cover data of the quarter keeps the factors `F_l` of the separation input; `CoverFieldAbs`

The field `cover` (`QD.cover_of_C`) and its inputs (`QD.q_src_of_cover`, `QD.q_scalarSource_of`, `QD.quarterScalarT_of`)
are existence statements; the absolute irreducibility concerns the SAME `F_l`. Here the three steps are restated with the
factor tracked (`q_scalarSource_of'` is the proof with the conjunct `ss.F = src.F` added, the others are short):

* `exists_src`, `exists_scalarT`, `qcover_of_scalarT` — `q.cd.F = pre.F`.
* `QuarterSepParamInput` (named input): the hypothesis of `QD.quarterScalarT_of_pre` together with, for each list,
  a generic point of `{F_i = 0}` in `L_i ∩ ker n_i` (`w2-a7.tex` l.740–742, 757–759; `w3-norm.tex` l.214–215).
* `coverFieldListParam_of`, **`coverFieldAbs_of_sep : NormEstimateC → QuarterTangentEInput → QuarterSepParamInput →
  QD2.CoverFieldAbs`**.
-/

open MvPolynomial

noncomputable section

namespace Circle.CP

open S45 S45.Sep QD

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- `q_scalarSource_of` with the factor tracked -/
theorem q_scalarSource_of' (src : QSepSource QM S3 ED Δ Dx) (ex : QSepExtra src) :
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

/-- `q_src_of_cover` with the factor tracked -/
theorem exists_src (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx)
    (inp : QSepCoverIn QM S3 ED Δ Dx) (ex : QSepExtraIn inp) :
    ∃ src : QSepSource QM S3 ED Δ Dx, src.F = inp.F ∧ Nonempty (QSepExtra src) := by
  obtain ⟨e, τ, hτw, hτc⟩ := q_exists_e_tau hΔ inp
  obtain ⟨Num, Den, hDen, hrat, hcop⟩ := q_exists_rep_sval hΔ hDx inp
  let src : QSepSource QM S3 ED Δ Dx := ⟨inp.s₀, inp.hs₀, inp.AF, inp.hS, inp.hi, inp.hii, inp.hiii,
    inp.d, inp.hd, inp.w, inp.hw, e, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, q_pol_of hΔ inp, inp.F,
    inp.sepA⟩
  obtain ⟨⟨Num₁, hmult, hmult1⟩, hhN, hhD, hcD, hcN, hch⟩ := ex.low Num Den hDen hrat hcop
  exact ⟨src, rfl, ⟨ex.F_irr, Num₁, hmult, hmult1, ex.F_dvd, ex.F_conj, ex.F_graph, hhN, hhD, hcD, hcN, hch⟩⟩

/-- `quarterScalarT_of` at one orbit, with the factor tracked -/
theorem exists_scalarT (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx) (src : QSepSource QM S3 ED Δ Dx)
    (ex : QSepExtra src) : ∃ q : QuarterScalarT QM S3 ED Δ, q.ss.F = src.F := by
  obtain ⟨ss, hF, hd, hfac, h0⟩ := q_scalarSource_of' src ex
  obtain ⟨𝒟, h𝒟0, h𝒟f, hprim, htan, hdiv⟩ := q_sepBQ_of hΔ hDx src ss.A' ss.B h0 hfac
  refine ⟨⟨ss.toSource fun l => (S3.hf l).2.2.1, 𝒟, h𝒟0, h𝒟f, normDown ss.d 𝒟, ?_, ?_, ?_⟩, hF⟩
  · exact coverSubst_normDown ss.hd 𝒟
  · intro p hp hpL
    rw [hd] at hpL
    exact ⟨involvesX_of_dvd_prim hp hprim hpL, htan p hp hpL⟩
  · intro Y hY P hP
    rw [hd]
    exact hdiv Y hY P hP

/-- `QD.cover_of_C` at one orbit, with the factor tracked -/
theorem qcover_of_scalarT (hN : NormEstimateC) (hE : QuarterTangentEInput) (hΔ : IsQuarterActive QM S3 ED Δ)
    (q : QuarterScalarT QM S3 ED Δ) : ∃ qc : QB.QCoverData QM.T S3.f, qc.cd.F = q.ss.F := by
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
  have h := le_trans ((q.ss.toScalarData (s3_hf S3)).width_le q.𝒟_ne q.𝒟_fac) hW
  exact ⟨⟨(q.ss.toScalarData (s3_hf S3)).toCore.toData (1 / 2) (lt_of_le_of_lt h (by norm_num)), h⟩, rfl⟩

/-- **named input**: the quarter separation data of `quarterScalarT_of_pre` (`QSepCoverPre`, `QSepExtraIn`)
together with, for each list `i`, a generic point of `{F_i = 0}` in `L_i ∩ ker n_i`: `y₀ ∈ L_i` with `n_i(y₀) = 0` such
that every polynomial in `(w, x_i)` vanishing at `(w, y₀)` is a multiple of `F_i` (the graph point: `F_i` is the
equation of the closure of the projected distinguished graph, whose points lie in `L_i ∩ ker n_i`) -/
def QuarterSepParamInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
      (pre : QSepCoverPre QM S3 ED Δ Dx), Nonempty (QSepExtraIn (pre.toIn hDx)) ∧
      ∀ i : Fin 3, ∃ y₀ ∈ potKer pre.AF i, ∑ a, pre.AF.nv i a * y₀ a = 0 ∧
        ∀ G : Pwx m₁ m₂ m₃, OnlyList i G → aeval (ptY pre.w i y₀) G = 0 → pre.F i ∣ G

/-- the input gives the hypothesis of `quarterScalarT_of_pre` -/
theorem quarterScalarT_of_sepParam (h : QuarterSepParamInput) : QuarterScalarTInput :=
  quarterScalarT_of_pre fun QM S3 ED Δ hΔ => by
    obtain ⟨Dx, hDx, pre, hex, -⟩ := h QM S3 ED Δ hΔ
    exact ⟨Dx, hDx, pre, hex⟩

/-- **the list-level parametrization of the cover factors** -/
theorem coverFieldListParam_of (hN : NormEstimateC) (hE : QuarterTangentEInput) (h : QuarterSepParamInput) :
    CoverFieldListParam := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨Dx, hDx, pre, ⟨ex⟩, hgen⟩ := h QM S3 ED Δ hΔ
  obtain ⟨src, hsrc, ⟨ex'⟩⟩ := exists_src hΔ hDx (pre.toIn hDx) ex
  obtain ⟨q, hq⟩ := exists_scalarT hΔ hDx src ex'
  obtain ⟨qc, hqc⟩ := qcover_of_scalarT hN hE hΔ q
  refine ⟨qc, fun l => ?_⟩
  have hF : qc.cd.F l = pre.F l := by rw [hqc, hq, hsrc]; rfl
  rw [hF]
  exact listParam_of_pre hΔ hDx pre l (hgen l)

/-- **`CoverFieldAbs`** (`prop:w3-sep`: the field `cover` with absolutely irreducible factors) from the corrected Q30,
the quarter tangency input and the separation data with a generic graph point -/
theorem coverFieldAbs_of_sep (hN : NormEstimateC) (hE : QuarterTangentEInput) (h : QuarterSepParamInput) :
    QD2.CoverFieldAbs :=
  coverFieldAbs_of_listParam (coverFieldListParam_of hN hE h)

end Circle.CP
