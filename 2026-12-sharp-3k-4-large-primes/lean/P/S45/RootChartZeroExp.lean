import P.S45.RootChartZero

/-!
# S45/RootChartZeroExp — `eq_zero_of_curveHom` in the form used by the graph-point cone

`eq_zero_of_curveHom` (`RootChartZero.lean`) takes an element of `specAlg f` and curves with
`γ s none ≠ 1`; the graph-point cone (`GraphChartY1`, written against an earlier copy) states it for `r ∈ specAlg f`
and curves with `γ s none = exp s`. `eq_zero_of_curveHom_exp`: the earlier statement, from the root chart's.
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

theorem eq_zero_of_curveHom_exp {k : ℕ} (f : Fin k → 𝕂) {r : 𝕂} (hr : r ∈ specAlg f)
    (h : ∀ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 →
      ∃ (γ : ℝ → ZX m₁ m₂ m₃ → ℂ) (x₀ : Idx m₁ m₂ m₃ → ℂ) (ε : ℝ) (H : CurveHom f γ ε), 0 < ε ∧
        (∀ s ∈ Set.Ioo 0 ε, γ s none = Complex.exp s) ∧
        Tendsto γ (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 x₀) ∧
        MvPolynomial.eval x₀ c ≠ 0 ∧ ∀ s ∈ Set.Ioo 0 ε, H.hom s ⟨r, hr⟩ = 0) : r = 0 := by
  have := eq_zero_of_curveHom f ⟨r, hr⟩ fun c hc => by
    obtain ⟨γ, x₀, ε, H, hε, hγ0, hγ, hx₀, hH⟩ := h c hc
    refine ⟨γ, ε, H, x₀, hε, fun s hs => ?_, hγ, hx₀, hH⟩
    rw [hγ0 s hs, ← Complex.ofReal_exp, ← Complex.ofReal_one, Ne, Complex.ofReal_inj, Real.exp_eq_one_iff]
    exact ne_of_gt hs.1
  exact congrArg Subtype.val this
