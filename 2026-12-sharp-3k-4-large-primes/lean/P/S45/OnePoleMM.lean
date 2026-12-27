import P.S45.PCoverGrid
import P.Curve.OnePoleVal

/-!
# S45/OnePoleMM — the one-pole grid input of the power cover, corrected statement (w2-a7.tex l.652–664)

**Statement finding.** `OnePoleGrid ED s₀` (`S45/PCoverGrid.lean`) is a Prop about an arbitrary trio, an
arbitrary `EigenData` and an arbitrary index, with no hypothesis; by `powerRoot_normalized` it forces
`LField ED s₀ = ℂ(w)`, `z = wⁿ`. The source proves the one-pole function only at a matched minimum, for `s₀` in the
positive active orbit, after `prop:w2-mixed` (so that `λ_{s₀}(Y) ∈ 𝕃[x]` for polynomial kernel fields `Y`).
Corrected form, frozen here under a new name:

* **`OnePoleGridMM`** : for every matched minimum `MM`, `S3 : S3Data MM.T`, `ED`, `Δ` with
  `IsPositiveActive MM S3 ED Δ`, every `s₀ ∈ Δ`, and B4.12 (ii) at `s₀` (`hii`, the hypothesis of the polar cover's
  `powerRootIn_of`): `OnePoleGrid ED s₀`.
  Exact difference from `OnePoleGrid`: the three hypotheses; the conclusion is the Prop, word for word.
* `OnePoleVal`, **`OnePoleValMM`** : the same with `OnePoleValAt` (valuation form, `Curve/OnePoleVal.lean`).
* `onePoleGrid_of_val`, `onePoleGridMM_of_val` : block V (valuation form ⟹ integral form).
-/

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- the one-pole grid in valuation form -/
def OnePoleVal (ED : EigenData T) (s₀ : Fin ED.n) : Prop :=
  ∃ a : ℝ, a < 1 / 2 ∧ ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧
    ∃ Ps : CirclePlan.Curve.Place (LField ED s₀), Ps.ord (zL ED s₀ - 1) = 1 ∧
      CirclePlan.Curve.OnePoleValAt (zL ED s₀) Ps a Q

/-- block V at the level of `𝕃` -/
theorem onePoleGrid_of_val {ED : EigenData T} {s₀ : Fin ED.n} (h : OnePoleVal ED s₀) : OnePoleGrid ED s₀ := by
  have _ := LField_finite ED s₀
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, fun Q₀ => ?_⟩
  obtain ⟨Q, h1, h2, Ps, h3, h4⟩ := h Q₀
  exact ⟨Q, h1, h2, Ps, h3, CirclePlan.Curve.onePoleAt_of_val (zL_transcendental ED s₀) h2 h4⟩

/-- **FROZEN STATEMENT (corrected C3): the one-pole grid at a matched minimum, for the positive active orbit**
(w2-a7.tex `prop:w2-cover`, "One pole", l.652–664) -/
def OnePoleGridMM : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ∀ s₀ ∈ Δ,
    (∀ Y, PolyKernelField MM.T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃) →
    OnePoleGrid ED s₀

/-- **FROZEN STATEMENT: the same in valuation form** (the target of the grid blocks) -/
def OnePoleValMM : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ∀ s₀ ∈ Δ,
    (∀ Y, PolyKernelField MM.T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃) →
    OnePoleVal ED s₀

/-- block V -/
theorem onePoleGridMM_of_val (h : OnePoleValMM) : OnePoleGridMM :=
  fun MM S3 ED Δ hΔ s₀ hs hii => onePoleGrid_of_val (h MM S3 ED Δ hΔ s₀ hs hii)

end Sep

end S45

end Circle
