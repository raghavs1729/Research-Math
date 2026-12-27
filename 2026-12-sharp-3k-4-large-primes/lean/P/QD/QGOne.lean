import P.QD.Dist
import P.S45.DistPuiseuxOne

/-!
# QD/QGOne — `QuarterChartInput` and `QuarterOneInput` from one chart input at the quarter and Puiseux at `z − 1`

Source: w2-a7.tex l.623–627 (`prop:w2-mixed`, "Vanishing at one": "On the distinguished chart `S_ℓ(1,x) = ∏_i u_i(x_i)`
(the conormals reduce to the sums and `ρ → 1`), so `m_ℓ` vanishes at `z = 1`, while every other `m_λ` is regular
there"), applied at the quarter by w3-norm.tex l.156–167 (`prop:w3-mixed`); the chart lemmas at the quarter by
w3-norm.tex l.21–55 (`lem:w3-Zprops`, last sentence and the paragraph "Proposition w2-tri and Lemma w2-leaves").

Section 4's form (files `P/S45/DistOne.lean`, `DistPuiseuxOne.lean`, `DistLogEq.lean`,
copied unchanged): `hone_of_chart` derives `hone` from the chart inputs (N), (C) at `s₀ ∈ Δ` and `DistOne`, and
`DistOne.ofPuiseux` builds `DistOne` from the library statement `PuiseuxAtOne` (owner: library argument
; statement fixed by the distinguished form) and one chart value at `z = 1`.

* `QuarterChartOneInput` — named input (quarter): at some `s₀ ∈ Δ` and `N : DistNormal ED s₀`, the chart inputs
  (C), (L), (Sub) for every `Dx` (as in `QuarterChartInput`) AND the value at `z = 1`: an extension `v` of the
  `(z − 1)`-adic order with `v(S_N / U − 1) < 1`, `U = ∏_i u_i(x_i)` (the field `at_one` of `DistOne`, at the
  same `N`). It is `QuarterChartInput` with the chart value at `t = 0` added (the same chart: "`ρ(0,v) = 1`,
  `ν(0,·) = u`", outline B3.5 at `t = 0`).
* `quarterChart_of : QuarterChartOneInput → QuarterChartInput` (forget the value at one).
* `quarterOne_of : QuarterChartOneInput → (∀ m₁ m₂ m₃, PuiseuxAtOne m₁ m₂ m₃) → QuarterOneInput`.

The `N` must be the same in both parts (the vanishing at one is a statement about the distinguished sheet of the
chart), hence one input, not two.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **named input (quarter)**: the chart inputs (C), (L), (Sub) of section 4's `distinguished_of` at some `s₀ ∈ Δ`
with normal data `N` (input (N)), and the chart value at `z = 1` at the same `N` (`DistOne.at_one`) -/
def QuarterChartOneInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ s₀ ∈ Δ, ∃ N : DistNormal ED s₀,
      (∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)), PdExt Dx →
        DistConst ED Dx s₀ ∧ DistLog N Dx ∧ DistSub N Dx) ∧
      ∃ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt (X none - 1) v ∧
        v (Sval (Kbar m₁ m₂ m₃) QM.T N.ρ N.ν / uProd m₁ m₂ m₃ - 1) < 1

/-- `QuarterChartInput` from `QuarterChartOneInput` -/
theorem quarterChart_of (hC : QuarterChartOneInput) : QuarterChartInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨s₀, hs₀, N, hN, -⟩ := hC QM S3 ED Δ hΔ
  exact ⟨s₀, hs₀, N, hN⟩

/-- the `S` of any active form of `s₀` is the chart's (section 4's `sval_chart`, any trio with nonempty lists) -/
theorem sval_chart_q {T : Trio m₁ m₂ m₃} (ED : EigenData T) {Δ : Finset (Fin ED.n)}
    (hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (horb : ED.IsOrbit ↑Δ)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀) (hC : DistConst ED Dx s₀)
    (AF : ActiveForm ED Δ Dx s₀) :
    Sval 𝕂 T AF.ρ AF.nv = Sval 𝕂 T N.ρ N.ν := by
  have hJ := jointDecomp_of ED hpos.1 hpos.2.1 hpos.2.2
  have hU : ConormalUnique' ED s₀ := N.conormalUnique hJ
  have hnd : ∃ h ∈ jointSpace 𝕂 T (ED.lam s₀), ∃ l ∈ jointSpace 𝕂 T (ED.lam s₀), ∃ p,
      tauF 𝕂 T h l p ≠ 0 := by
    obtain ⟨h0, -, hν0⟩ := N.onto 0
    obtain ⟨h1, hh1, hν1⟩ := N.onto 1
    obtain ⟨h2, hh2, hν2⟩ := N.onto 2
    refine ⟨h1, hh1, h2, hh2, h0, ?_⟩
    rw [← T3_eq_tauF, N.sf hh1 hh2, hν0, hν1, hν2, (single_cross_dot _).2.1]
    simpa using N.ρ_ne
  let AF₀ : ActiveForm ED Δ Dx s₀ := N.toAF hDx hJ horb hs₀ hC
  obtain ⟨c, hc, hρ⟩ := forms_relate hU hnd AF₀ AF
  exact sval_eq_of_relate AF₀ AF c hc hρ

/-- the vanishing at one at the quarter, per orbit, from (N), (C) and `DistOne` (section 4's `hone_of_chart`) -/
theorem quarter_hone_at (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀) (hC : DistConst ED Dx s₀)
    (O : DistOne N Dx) (AF : ∀ s : Δ, ActiveForm ED Δ Dx s) (u w : Idx m₁ m₂ m₃)
    (huw : listOf u ≠ listOf w) :
    ∀ A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ, B ≠ 0 → polyBar B * mixedMΔ AF u w = polyBar A → atOne A = 0 := by
  have hpos := quarter_pos QM
  classical
  refine hone_of_small O.padic (prod_small _ ⟨s₀, hs₀⟩ ?_ fun s => mixed_reg O.v O.logreg u w _)
  show O.v (Dx u (Dx w (Sval 𝕂 QM.T (AF ⟨s₀, hs₀⟩).ρ (AF ⟨s₀, hs₀⟩).nv) /
    Sval 𝕂 QM.T (AF ⟨s₀, hs₀⟩).ρ (AF ⟨s₀, hs₀⟩).nv)) < 1
  rw [sval_chart_q ED hpos hΔ.1 hDx hs₀ N hC (AF ⟨s₀, hs₀⟩)]
  exact mixed_small hpos hDx N O huw

/-- **`QuarterOneInput`, exactly the form `QD.quarter_mixed_zero_final` consumes**, from the quarter chart input
with its value at one and the library statement `PuiseuxAtOne` (the exact form) -/
theorem quarterOne_of (hC : QuarterChartOneInput) (hP : ∀ m₁ m₂ m₃ : ℕ, PuiseuxAtOne m₁ m₂ m₃) :
    QuarterOneInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ Dx hDx AF u w huw
  obtain ⟨s₀, hs₀, N, hN, v, hv, hone⟩ := hC QM S3 ED Δ hΔ
  exact quarter_hone_at QM S3 ED Δ hΔ Dx hDx hs₀ N (hN Dx hDx).1
    (DistOne.ofPuiseux N (hP m₁ m₂ m₃) hDx v hv hone) AF u w huw

end Circle.QD
