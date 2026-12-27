import P.S45.ActiveLeaves
import P.Circle.QActiveStatements

/-!
# QD/Section4 — `P/QC/Section4.lean` against section 4's own files

Copy of `P/QC/Section4.lean` with the import `P.QC.S45.ActiveLeaves` (the quarter chart's
module-renamed copies of section 4, made while section 4 still used `gram`) replaced by `P.S45.ActiveLeaves`
(section 4 adopted the `altGram` names at the cover argument), and the namespace `Circle.QC` replaced by `Circle.QD`,
so that these results can be used together with the other section 4 files (`P.S45.PoleFinal`,...). Text and
proofs otherwise unchanged; the handover, step 5, asks for exactly this.

* `QuarterDistinguished` — named input: a distinguished active form at the quarter (section 4's `Distinguished`).
* `quarter_section4`, `quarter_activeLeaves_proof` (Q27, verbatim), `quarter_logEquations_exists` (Q28, corrected).
-/

open Matrix Module

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- **named input**: a distinguished active form at the quarter -/
def QuarterDistinguished : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)), PdExt Dx →
      ∃ s₀ ∈ Δ, Nonempty (Distinguished ED Δ Dx s₀)

theorem quarterU_le_Hgen {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    quarterU ED Δ ≤ Hgen T := by
  rw [quarterU, Submodule.span_le]
  exact fun h hh => hh.1

theorem quarter_pos (QM : QuarterModel m₁ m₂ m₃) : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ :=
  ⟨by have := QM.counts.1; omega, by have := QM.counts.2.1; omega, by have := QM.counts.2.2; omega⟩

/-- **B4.3, B4.4, B4.6 at the quarter** from a distinguished form -/
theorem quarter_section4 (hD : QuarterDistinguished) (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx) :
    ∃ AF : ∀ s : Δ, ActiveForm ED Δ Dx s.1, (∀ s, Section4 (AF s)) ∧
      ∀ g ∈ Gsp ED Δ, ∀ h ∈ Gsp ED Δ, ∀ p,
        tauF (Kbar m₁ m₂ m₃) QM.T g h p = ∑ s : Δ, simpleForm (Kbar m₁ m₂ m₃) (AF s).ρ (AF s).nv g h p := by
  obtain ⟨s₀, hs₀, ⟨D₀⟩⟩ := hD QM S3 ED Δ hΔ Dx hDx
  obtain ⟨horb, hd, -, hact, -⟩ := hΔ
  exact section4_of (quarter_pos QM) hDx (galClosed_active (quarterU_le_Hgen ED Δ) hact) horb
    (fun s hs => by rw [hd s hs]; exact one_ne_zero) hs₀ D₀

/-- **Q27**, `quarter_activeLeaves`, verbatim, from `QuarterDistinguished` -/
theorem quarter_activeLeaves_proof (hD : QuarterDistinguished) : quarter_activeLeavesStatement := by
  intro m₁ m₂ m₃ _hQU QM S3 ED Δ hΔ Dx hDx
  obtain ⟨h₁, h₂, h₃⟩ := quarter_pos QM
  refine ⟨jointDecomp_of ED h₁ h₂ h₃, ?_⟩
  obtain ⟨AF, -, hτ⟩ := quarter_section4 hD QM S3 ED Δ hΔ Dx hDx
  exact ⟨AF, hτ⟩

/-- **Q28, corrected (existence) form**: active forms for all of `Δ` satisfying the log equations -/
theorem quarter_logEquations_exists (hD : QuarterDistinguished) (QM : QuarterModel m₁ m₂ m₃)
    (S3 : S3Data QM.T) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx) :
    ∃ AF : ∀ s : Δ, ActiveForm ED Δ Dx s.1, ∀ s : Δ,
      let S := Sval (Kbar m₁ m₂ m₃) QM.T (AF s).ρ (AF s).nv
      let α := alphaLog (Kbar m₁ m₂ m₃) QM.T (AF s).nv
      S ≠ 0 ∧
      (∀ i a, listOf a = i → α i a * S = Dx a S) ∧
      (∀ i v, ∀ g ∈ Gsp ED Δ,
        ∑ a, dDir Dx v (α i a) * g a + (∑ a, α i a * v a) * (∑ a, α i a * g a) = 0) ∧
      (∀ i, ∀ g ∈ kerF (Kbar m₁ m₂ m₃) QM.T, ∑ a, α i a * g a = ED.lam s g) := by
  obtain ⟨AF, h4, -⟩ := quarter_section4 hD QM S3 ED Δ hΔ Dx hDx
  exact ⟨AF, fun s => (h4 s).1⟩

end Circle.QD
