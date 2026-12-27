import P.S45.OnePoleDefs

/-!
# S45/OnePoleDefs0 — frozen variant of block S including the point `n = 0` (`T = 1`)

the Lean grid uses the row exponent `j` (paper: `j − 1`), so `det G` vanishes at
`T = 1` as well; blocks S and A treat `n = 0` as a point of `𝒮`. `SimplePoleS` (`OnePoleDefs.lean`) is unchanged.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

/-- **FROZEN (block S, variant with `n = 0`): at most simple poles at the points of `𝒮 ∪ {0}`** (`T_0 = 1`;
the Lean grid has `det G = 0` there too). As `SimplePoleS` with `n ∈ {0..⌊aQ⌋ − L}`. (w2-a7.tex l.655–657; `det G_i` has a simple
zero at `T_n`, `lem:w2-inputs`). Same data as block I; at a valuation centred at `T_n`, `n ∈ 𝒮`:
`w((T − T_n) λ_s(Y)) ≤ 1` for every `s` with `d_s ≠ 0`. -/
def SimplePoleS0 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (L dF : ℕ),
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∀ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
      (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k → BandVanish MM.T Q clA L c → PolyKernelField MM.T Y →
      IsSectionField MM.T Q clA Y c →
    ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA MM.T Q clA f)) →
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ∀ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1 →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → w (ι (TF - cC (zeta Q ^ n)) * ψb (lamHat ED s Y)) ≤ 1

end Sep

end S45

end Circle
