import P.S3.GraphPtSeedGlue

/-!
# S3/GraphPtGlueDefs — the glue of the seed: the statement of the facts used (step 1)

`SeedFacts T G`: there is ONE bundle point `(t₀, v₀, w₀)` (all `ν_i(w₀) ≠ 0`) and a bundle ball around it on which
the facts `BFacts` hold (kernel `⊆ H₀ ⊕ ℂ w`, eigenform identity on `K_y`). This is all the glue needs from B3.5:
the first hypothesis of `SeedSelAt` holds at this point (with the same point and ball for every `r`), and every
vanishing statement spreads from one bundle ball to the whole bundle (block C).
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

/-- one bundle ball with the facts of B3.5 at `x = y + w` -/
def SeedFacts (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ (t₀ : ℂ) (v₀ w₀ : Idx m₁ m₂ m₃ → ℂ) (r₀ : ℝ), 0 < r₀ ∧ G.Pt t₀ v₀ ∧ w₀ ∈ G.Kker T t₀ v₀ ∧
    (∀ i, G.nu t₀ v₀ w₀ i ≠ 0) ∧ ∀ t v w, BNear T G t₀ v₀ w₀ r₀ t v w → BFacts T G t v w

end S3.GPt
