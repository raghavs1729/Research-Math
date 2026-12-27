import P.QD.Mixed
import P.S45.DistChart

/-!
# QD/Dist — `QuarterDistinguished` and `QuarterConormalUnique` from the chart inputs of the distinguished form

Section 4's `S45.distinguished_of` (`P/S45/DistChart.lean`, copied unchanged)
builds the record `Distinguished` for ANY trio from the joint decomposition, the orbit and four chart inputs at one
`s₀ ∈ Δ` (`DistNormal` (N), `DistConst` (C), `DistLog` (L), `DistSub` (Sub); statements of `w2-a6.tex`
`eq:w2-detrho`, `prop:w2-planes`, `w2-a7.tex` `lem:w2-leaves`, `lem:w2-log`, `lem:w2-dual` at the generic point).
`S45.conormalUnique_conj` gives B4.3u for every conjugate of `s₀` from (N) alone.

At the quarter the source uses the same lemmas with `𝒰` in place of the span of the positive fields
(`w3-norm.tex` `lem:w3-Zprops`, last sentence: "Proposition `prop:w2-tri` and Lemma `lem:w2-leaves` also hold");
the joint decomposition holds for every trio (`S45.jointDecomp_of`), the orbit is part of `IsQuarterActive`.

* `QuarterChartInput` — named input: the four chart inputs at some `s₀ ∈ Δ`, for every active orbit.
* `quarterDistinguished_of_chart : QuarterChartInput → QuarterDistinguished`.
* `quarterConormalUnique_of_chart : QuarterChartInput → QuarterConormalUnique`.
* `quarter_mixed_zero_chart` — Q31 verbatim from the chart inputs, `QuarterOneInput` and `QuarterNormCount2`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- **named input**: the chart inputs (N), (C), (L), (Sub) of section 4's `distinguished_of` at some member of
`Δ`, for every active orbit at the quarter -/
def QuarterChartInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ s₀ ∈ Δ, ∃ N : DistNormal ED s₀,
      ∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)), PdExt Dx →
        DistConst ED Dx s₀ ∧ DistLog N Dx ∧ DistSub N Dx

/-- **`QuarterDistinguished`** from the chart inputs -/
theorem quarterDistinguished_of_chart (hC : QuarterChartInput) : QuarterDistinguished := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ Dx hDx
  obtain ⟨s₀, hs₀, N, hN⟩ := hC QM S3 ED Δ hΔ
  obtain ⟨hc, hl, hsub⟩ := hN Dx hDx
  obtain ⟨h₁, h₂, h₃⟩ := quarter_pos QM
  exact ⟨s₀, hs₀, ⟨distinguished_of N hDx (jointDecomp_of ED h₁ h₂ h₃) hΔ.1 hs₀ hc hl hsub⟩⟩

/-- **`QuarterConormalUnique`** (B4.3u at the quarter) from the chart input (N) -/
theorem quarterConormalUnique_of_chart (hC : QuarterChartInput) : QuarterConormalUnique := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ t ht
  obtain ⟨s₀, hs₀, N, -⟩ := hC QM S3 ED Δ hΔ
  obtain ⟨h₁, h₂, h₃⟩ := quarter_pos QM
  obtain ⟨σ, hσ⟩ := conj_of_orbit hΔ.1 hs₀ ht
  exact conormalUnique_conj N (jointDecomp_of ED h₁ h₂ h₃) hσ

/-- **Q27, verbatim**, from the chart inputs -/
theorem quarter_activeLeaves_chart (hC : QuarterChartInput) : quarter_activeLeavesStatement :=
  quarter_activeLeaves_proof (quarterDistinguished_of_chart hC)

/-- the log equations for EVERY active form (the original statement, now stronger
than `quarter_logEquations`) -/
def QuarterLogAll : Prop :=
  ∀ (_ : QuarterUnitaryRankBound) {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (_ : IsQuarterActive QM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (_ : PdExt Dx)
    (s : Fin ED.n) (_ : s ∈ Δ) (AF : ActiveForm ED Δ Dx s),
    let S := Sval (Kbar m₁ m₂ m₃) QM.T AF.ρ AF.nv
    let α := alphaLog (Kbar m₁ m₂ m₃) QM.T AF.nv
    S ≠ 0 ∧
    (∀ i a, listOf a = i → α i a * S = Dx a S) ∧
    (∀ i v, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx v (α i a) * g a + (∑ a, α i a * v a) * (∑ a, α i a * g a) = 0) ∧
    (∀ i, ∀ g ∈ kerF (Kbar m₁ m₂ m₃) QM.T, ∑ a, α i a * g a = ED.lam s g)

/-- **Q28 for every active form** from `QuarterDistinguished` and unique conormals: `S` and `α` do not depend on
the active form (`sval_unique`, `alphaLog_unique`) -/
theorem quarter_logEquations_all (hD : QuarterDistinguished) (hU : QuarterConormalUnique) : QuarterLogAll := by
  intro _hQU m₁ m₂ m₃ QM S3 ED Δ hΔ Dx hDx s hs AF
  obtain ⟨AF', h4, -⟩ := quarter_section4 hD QM S3 ED Δ hΔ Dx hDx
  have hd : ED.d s ≠ 0 := by rw [hΔ.2.1 s hs]; exact one_ne_zero
  have hS : Sval (Kbar m₁ m₂ m₃) QM.T AF.ρ AF.nv =
      Sval (Kbar m₁ m₂ m₃) QM.T (AF' ⟨s, hs⟩).ρ (AF' ⟨s, hs⟩).nv :=
    sval_unique (hU QM S3 ED Δ hΔ s hs) (tau_nondeg hd) AF (AF' ⟨s, hs⟩)
  have hα : alphaLog (Kbar m₁ m₂ m₃) QM.T AF.nv = alphaLog (Kbar m₁ m₂ m₃) QM.T (AF' ⟨s, hs⟩).nv :=
    alphaLog_unique (hU QM S3 ED Δ hΔ s hs) (AF' ⟨s, hs⟩) AF
  have h := (h4 ⟨s, hs⟩).1
  simp only at h ⊢
  rw [hS, hα]
  exact h

/-- **Q28, `quarter_logEquations` (current form, `∃ AF`), verbatim**, from `QuarterDistinguished` -/
theorem quarter_logEquations_verbatim (hD : QuarterDistinguished) : quarter_logEquationsStatement := by
  intro m₁ m₂ m₃ _hQU QM S3 ED Δ hΔ Dx hDx s hs
  obtain ⟨AF', h4, -⟩ := quarter_section4 hD QM S3 ED Δ hΔ Dx hDx
  exact ⟨AF' ⟨s, hs⟩, (h4 ⟨s, hs⟩).1⟩

/-- **Q28, verbatim**, from the chart inputs -/
theorem quarter_logEquations_chart (hC : QuarterChartInput) : quarter_logEquationsStatement :=
  quarter_logEquations_verbatim (quarterDistinguished_of_chart hC)

/-- **Q28 for every active form**, from the chart inputs -/
theorem quarter_logEquations_all_chart (hC : QuarterChartInput) : QuarterLogAll :=
  quarter_logEquations_all (quarterDistinguished_of_chart hC) (quarterConormalUnique_of_chart hC)

/-- **Q31, verbatim**, from the chart inputs, the vanishing at one and the norm count -/
theorem quarter_mixed_zero_chart (hC : QuarterChartInput) (hone : QuarterOneInput)
    (hnorm : QuarterNormCount2) : quarter_mixed_zeroStatement :=
  quarter_mixed_zero_proof (quarterDistinguished_of_chart hC) (quarterConormalUnique_of_chart hC) hone hnorm

end Circle.QD
