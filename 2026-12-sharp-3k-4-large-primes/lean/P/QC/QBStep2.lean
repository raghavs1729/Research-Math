import P.QC.QBStep

/-!
# QC/QBStep2 — `QuarterBundleStep` from two named inputs

`QC2.QuarterBundleStep` (QC2Resp, first paragraph of the proof of `lem:w3-response`, `w3-orbit.tex` l.270–277) is
proved from

* `QBun.QuarterDegU0` — `deg 𝒰_Q ≥ 0` (`lem:w3-degU`, l.207–222) for the orbit of a polar form, under the
  hypotheses of the bundle step. **Statement finding**: `QD2.QuarterDegU` asks for `IsQuarterActive`, a conclusion
  of the orbit field which is proved from the bundle step; the source proves `lem:w3-degU` before `lem:w3-cp` and
  `lem:w3-response`. Exact difference: `IsQuarterActive QM S3 ED Δ` is replaced by `∀ s, 1 ≤ ED.d s`, `ED.d i₀ = 1`,
  `IsPolarOn ED (Hgen QM.T) i₀`, with `Δ = galOrbit ED i₀`, and no `S3Data`.
* `QBun.QuarterSumsVanish` — piece (1): if every regular section of `𝒰` has list sums reducing to `0`, then every
  Laurent vector of the substituted `𝒰` has list sums vanishing at the points `ζ^s`, `s < Q/4`, of `𝒮`
  (l.271–272: "at `ξ ∈ 𝒮` the regular sections of `𝒰_Q` form `𝒰_𝒪`", by the proof of `lem:w3-integral`,
  l.200–203: the valuation of `T − ξ` on `𝗄(T)` is the valuation of `s` on `ℂ(v,t)(s)`).
-/

open MvPolynomial Circle Circle.QC S3

noncomputable section

namespace QBun

/-- **named input (`lem:w3-degU`)**, in the form available to the bundle step -/
def QuarterDegU0 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      DegNonneg QM.T Q {Y | (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ quarterU ED (QC2.galOrbit ED i₀)}

/-- **named input (piece (1) of the bundle step)**: the sums of the Laurent vectors of `𝒰_Q` vanish on `𝒮` -/
def QuarterSumsVanish : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    (∀ Y', RegSecE (quarterU ED (QC2.galOrbit ED i₀)) Y' → ∀ l, RegRed (usumE Y' l) 0) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q → ∀ hG : (∀ l, QC.ListGrid QM Q l),
      ∀ y : Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃),
        (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (y a)) ∈
          QC2.substSpan (QC2.psiK QM Q hG) (quarterU ED (QC2.galOrbit ED i₀)) →
        ∀ l : Fin 3, ∀ s, s < Q / 4 →
          QC2.evS Q s (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) = 0

/-- **`QuarterBundleStep`** from `lem:w3-degU` and piece (1) -/
theorem quarterBundleStep_of (hdeg : QuarterDegU0) (hS : QuarterSumsVanish) : QC2.QuarterBundleStep := by
  intro m₁ m₂ m₃ QM SD ED hd i₀ hi₀ hpol hred
  obtain ⟨q₁, Q₁, hq₁, H₁⟩ := hdeg QM ED hd i₀ hi₀ hpol
  obtain ⟨q₂, Q₂, hq₂, H₂⟩ := hS QM ED hd i₀ hi₀ hpol hred
  refine ⟨q₁ * q₂, max Q₁ Q₂, Nat.mul_pos hq₁ hq₂, fun Q _ hadm hQ hG => ?_⟩
  have h1 : Admissible q₁ Q := ⟨hadm.1, (Dvd.intro _ rfl).trans hadm.2⟩
  have h2 : Admissible q₂ Q := ⟨hadm.1, (Dvd.intro_left _ rfl).trans hadm.2⟩
  exact bundleStep_of_deg QM Q hG _ (H₁ Q h1 ((le_max_left _ _).trans hQ))
    (H₂ Q h2 ((le_max_right _ _).trans hQ) hG)

end QBun
