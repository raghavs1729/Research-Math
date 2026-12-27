import P.S45.Chart4TriGen
import P.S45.Chart4One
import P.S45.AlgBranchHol

/-!
# S45/Chart4Hol — the generic chart statements of this block without the hypothesis `S3.HolFDeriv`

`S3.HolFDeriv` is proved by `AlgBranch.holFDeriv` (file copied
unchanged).
-/

noncomputable section

namespace Circle

namespace S45

theorem holFDeriv_S3 : S3.HolFDeriv := AlgBranch.holFDeriv

variable {m₁ m₂ m₃ : ℕ}

/-- `chartTriFacts_generic` without `HolFDeriv` -/
theorem chartTriFacts_generic' (hU : UnitaryRankBound) (hstrip : StripTheorem)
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
          ChartTriFacts (G.sub (projE' x) δ) MM.T t v (ρ t v) vs A :=
  chartTriFacts_generic holFDeriv_S3 hU hstrip MM Rsp G hG hsep hb4

end S45

end Circle
