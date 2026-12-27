import P.S45.Chart4TriChart
import P.S45.TriMain
import P.S45.IsoSpectral

/-!
# S45/IsoChart — `eq:w2-isoU` and B4.2 at a chart point from the one open chart input

`ChartActive F`: the activity interface `CanonActive` (`IsoSpectral`) for the data `chartTri F` at the chart point,
for all `a` in a nonempty open set of `ℂ³` with `a₁a₂a₃ ≠ 0` (`prop:w2-tri` (iii): the orbit, the planes and the
lines at the points `x = y + Σ a_m v_m*`, and the loop in `a₁`). Named input, not proved here.

* `isoU_chart`: `ChartActive F` gives `(chartTri F).IsoU` (`eq:w2-isoU`).
* `triNilpAt_of_active`: `ChartActive F` gives `TriNilpAt G T t v ρ` (B4.2 at the chart point), with the proved
  algebraic core `triAlgebra_proof`.
-/

open Module

noncomputable section

namespace Circle

namespace S45

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ}
  {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ} {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ}
  {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- **the open chart input of `eq:w2-isoU`** (named; `prop:w2-tri` (iii) at the chart point) -/
def ChartActive (F : ChartTriFacts G T t v ρ vs A) : Prop :=
  ∃ Ω : Set (Fin 3 → ℂ), IsOpen Ω ∧ Ω.Nonempty ∧ (∀ a ∈ Ω, a 0 * a 1 * a 2 ≠ 0) ∧
    ∀ a ∈ Ω, F.chartTri.CanonActive a

/-- **`eq:w2-isoU` at the chart point** from the chart input -/
theorem isoU_chart (F : ChartTriFacts G T t v ρ vs A) (h : ChartActive F) : F.chartTri.IsoU := by
  obtain ⟨Ω, hΩ, hne, h0, h⟩ := h
  exact F.chartTri.isoU_of_canon hΩ hne h0 h

/-- **B4.2 at the chart point** from the chart input (algebraic core proved) -/
theorem triNilpAt_of_active (F : ChartTriFacts G T t v ρ vs A) (h : ChartActive F) :
    TriNilpAt G T t v ρ :=
  F.triNilpAt_of triAlgebra_proof (isoU_chart F h)

end S45

end Circle
