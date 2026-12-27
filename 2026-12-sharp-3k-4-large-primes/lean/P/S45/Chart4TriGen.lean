import P.S45.Chart4TriChart
import P.S3.ChartHessGen
import P.S3.ChartNormalGen
import P.S3.ChartSecondGen

/-!
# S45/Chart4TriGen — the facts of B4.2 at every point of a generic sub-chart

`chartTriFacts_generic`: on a sub-chart `G.sub (projE' x) δ` at a generic base point (outside the zeros of
one nonzero polynomial `c`), there is a function `ρ` such that at every point `(t, v)` of the sub-chart, for
lifts `vs` of the unit vectors and representing operators `A`, `ChartTriFacts` holds. Proved from the section 3
theorems (`S3.normalMaps_generic`, `S3.secondForms_identity_generic`,
`S3.hessianIdentities_generic`; files copied unchanged), with their inputs `HolFDeriv`, `UnitaryRankBound`,
`StripTheorem`, the focal chart, `hsep` (B3.4 on `E`) and claim (4) (`bDs = bEs`).

`triNilpAt_generic`: hence B4.2 (`TriNilpAt`) at every such point where `eq:w2-isoU` holds, given `TriAlgebra`.
-/

open Module Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

set_option maxHeartbeats 1000000 in
/-- **the facts of B4.2 at every point of a generic sub-chart** -/
theorem chartTriFacts_generic (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hb4 : bDs MM.T = bEs MM.T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, (∀ t v, (G.sub (projE' x) δ).Pt t v → G.Pt t v) ∧
      ∃ ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ, ∀ t v, (G.sub (projE' x) δ).Pt t v →
        ∃ (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)),
          ChartTriFacts (G.sub (projE' x) δ) MM.T t v (ρ t v) vs A := by
  obtain ⟨c₁, hc₁, H₁⟩ := S3.normalMaps_generic hHol hU hstrip MM Rsp G hG hsep
  obtain ⟨c₂, hc₂, H₂⟩ := S3.secondForms_identity_generic hU hstrip MM Rsp G hG hsep hb4
  obtain ⟨c₃, hc₃, H₃⟩ := S3.hessianIdentities_generic hHol hU hstrip MM Rsp G hG hsep hb4
  refine ⟨c₁ * c₂ * c₃, mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃, fun x hx hxρ => ?_⟩
  simp only [MvPolynomial.eval_mul] at hx
  have hx₁ : MvPolynomial.eval x c₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hx₂ : MvPolynomial.eval x c₂ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hx₃ : MvPolynomial.eval x c₃ ≠ 0 := right_ne_zero_of_mul hx
  obtain ⟨δ₁, hδ₁, hP₁, ρ, -, -, N⟩ := H₁ x hx₁ hxρ
  obtain ⟨δ₂, hδ₂, -, S⟩ := H₂ x hx₂ hxρ
  obtain ⟨δ₃, hδ₃, -, Hs⟩ := H₃ x hx₃ hxρ
  set δ := min δ₁ (min δ₂ δ₃)
  have h1 : δ ≤ δ₁ := min_le_left _ _
  have h2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min hδ₁ (lt_min hδ₂ hδ₃), fun t v hpt => hP₁ t v (S3.sub_mono hpt h1), ρ, fun t v hpt => ?_⟩
  obtain ⟨-, hν, hρ, hθ, -, hrad, hrep, hsa⟩ := N t v (S3.sub_mono hpt h1)
  obtain ⟨vs, hvs, hνvs, hanti⟩ := S ρ t v (S3.sub_mono hpt h2) hρ
  choose A hA using fun j => hrep (vs j) (hvs j)
  have HH := Hs ρ t v (S3.sub_mono hpt h3) hρ vs hvs hνvs hanti
  exact ⟨vs, A, {
    hν := hν
    hθ := hθ
    hrad := hrad
    hrep := hrep
    hsa := hsa
    hvs := hvs
    hνvs := hνvs
    hA := hA
    h2 := HH.1
    h3 := fun i j k hj hk => by
      obtain ⟨-, -, a, b, n⟩ := HH.2 A hA i j k hj hk
      exact ⟨a, b, n⟩ }⟩

/-- **B4.2 at the points of a generic sub-chart** where `eq:w2-isoU` holds, from the named algebraic core -/
theorem triNilpAt_generic (hTA : TriAlgebra) {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ}
    {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ} {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ}
    {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (F : ChartTriFacts G T t v ρ vs A)
    (hIso : F.chartTri.IsoU) : TriNilpAt G T t v ρ :=
  F.triNilpAt_of hTA hIso

end S45

end Circle
