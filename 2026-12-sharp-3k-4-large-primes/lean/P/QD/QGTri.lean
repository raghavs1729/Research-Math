import P.S45.Chart4TriGen
import P.QD.QGChart

/-!
# QD/QGTri — the facts of B4.2 at generic sub-chart points, for any trio with the unitary bound, and at the quarter

Section 4's bridge block (item (1), files `P/S45/Chart4Tri.lean`,
`Chart4TriChart.lean`, `Chart4TriGen.lean` copied unchanged) proves `S45.chartTriFacts_generic` from the section 3
sub-chart theorems for a matched minimum; `S45.triNilpAt_generic` (B4.2 at chart points from the named algebraic
core `TriAlgebra` and `eq:w2-isoU`) is already stated for any trio.

* `S45.chartTriFacts_generic_trio`: the same proof (verbatim, script substitution as in `QGChart`) over any trio with
  `2r ≤ 2k + 2` and nonempty lists, using the `S3.*_trio` of `QGChart`.
* `QD.quarter_chartTriFacts_generic`: the instance at a quarter model (unitary bound, Q16 and nonempty lists proved),
  remaining hypothesis `S3.HolFDeriv`.
-/

open Module Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

set_option maxHeartbeats 1000000 in
/-- **the facts of B4.2 at every point of a generic sub-chart** -/
theorem chartTriFacts_generic_trio (hHol : S3.HolFDeriv)
    (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : S3.Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hb4 : bDs T = bEs T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, (∀ t v, (G.sub (projE' x) δ).Pt t v → G.Pt t v) ∧
      ∃ ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ, ∀ t v, (G.sub (projE' x) δ).Pt t v →
        ∃ (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)),
          ChartTriFacts (G.sub (projE' x) δ) T t v (ρ t v) vs A := by
  obtain ⟨c₁, hc₁, H₁⟩ := S3.normalMaps_generic_trio hHol T hUT hn3 Rsp G hG hsep
  obtain ⟨c₂, hc₂, H₂⟩ := S3.secondForms_identity_generic_trio T hUT hn3 Rsp G hG hsep hb4
  obtain ⟨c₃, hc₃, H₃⟩ := S3.hessianIdentities_generic_trio hHol T hUT hn3 Rsp G hG hsep hb4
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

end S45

namespace QD

variable {m₁ m₂ m₃ : ℕ}

/-- **the facts of B4.2 at every point of a generic sub-chart, at the quarter** (the specialization argument's
`chartTriFacts_generic` with `MM.T` replaced by `QM.T`; `b_D = b_E` by Q16) -/
theorem quarter_chartTriFacts_generic (hHol : S3.HolFDeriv) (QM : QuarterModel m₁ m₂ m₃) :
    type_of% (fun Rsp G hG hsep => S45.chartTriFacts_generic_trio hHol QM.T (QA.quarterUnitaryRankBound QM)
      (quarter_nonempty3 QM) Rsp G hG hsep (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM)) :=
  fun Rsp G hG hsep => S45.chartTriFacts_generic_trio hHol QM.T (QA.quarterUnitaryRankBound QM)
    (quarter_nonempty3 QM) Rsp G hG hsep (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM)

end QD

end Circle
