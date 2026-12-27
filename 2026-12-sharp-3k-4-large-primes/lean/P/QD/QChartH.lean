import P.QD.Dist

/-!
# QD/QChartH — the quarter chart inputs at ONE active orbit (re-cut of `qgap_chart`, argument)

`QuarterChartInputAt QM S3 ED Δ`: (N), (C), (L), (Sub) at some `s₀ ∈ Δ`, for every `Dx` with `PdExt`: the local form of
`QuarterChartInput` at the skeleton's orbit (the global statement stays untouched and unused).
`conormalUnique_of_chartAt`: B4.3u at every member of `Δ` from the normal form `N` alone (local twin of
`quarterConormalUnique_of_chart`, same proof).
-/

noncomputable section

namespace Circle.QD

open S45

/-- **the quarter chart inputs at one active orbit** -/
def QuarterChartInputAt {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ s₀ ∈ Δ, ∃ N : DistNormal ED s₀,
    ∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)), PdExt Dx →
      DistConst ED Dx s₀ ∧ DistLog N Dx ∧ DistSub N Dx

/-- **B4.3u at the members of `Δ` from one normal form** (local twin of `quarterConormalUnique_of_chart`) -/
theorem conormalUnique_of_chartAt {m₁ m₂ m₃ : ℕ} {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T}
    {ED : EigenData QM.T} {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ) {s₀ : Fin ED.n}
    (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀) : ∀ t ∈ Δ, ConormalUnique ED t := by
  intro t ht
  obtain ⟨h₁, h₂, h₃⟩ := quarter_pos QM
  obtain ⟨σ, hσ⟩ := conj_of_orbit hΔ.1 hs₀ ht
  exact conormalUnique_conj N (jointDecomp_of ED h₁ h₂ h₃) hσ

end Circle.QD
