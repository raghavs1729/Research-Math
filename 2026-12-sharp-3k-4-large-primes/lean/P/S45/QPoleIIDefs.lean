import P.S45.QOnePoleGlue

/-!
# S45/QPoleIIDefs — piece (ii) of the split: the main-risk step, FROZEN

Paper lem:w3-section (b) (w3-norm.tex): "Suppose not. At each `ξ ∈ 𝒮`, `Y₀` is a regular section of `𝒰_Q`, i.e. an
element of `𝒰_𝒪` (proof of Lemma w3-integral); if its sums reduced to `g r` with `g ≠ 0`, Lemma w3-polar (b) would give
polar eigenvalues of `A_{Y₀}`, which are active since inactive forms vanish on `𝒰`. So the sums of `Y₀` vanish on
`𝒮`." The rest of (b) (`c = G^{−t} Y₀` polynomial of degree `≤ k_Q`, the short test Q22, `Y₀ = g x`) is the pointwise
part of `QSect.grid` (QD/QSectGrid.lean) after its call of `QSums.sums_vanish`.

**`QNoPoleSumsK`** (main risk of (ii)): given `QuarterPolarB`, for large admissible `Q`, a section of `𝒰_Q`
(field `qWinField … k_Q c`, a kernel field) on which no member of `Δ` has a pole at any datum at a point of `𝒮`
(`SDatum`: `ζ^n`, `n < ⌊aQ⌋ = Q/4`) has all its list sums vanishing at every point of `𝒮`:
`Σ_{a ∈ l} Σ_{u} c_{a,u}(p) ζ^{nu} = 0` (the sums of the substituted section `y_a = Σ_u c_{a,u}(p) T^u` at
`T = ζ^n`, as in `QBun.QuarterSumsVanish`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

/-- **FROZEN STATEMENT (main risk of piece (ii))** — see the module doc -/
def QNoPoleSumsK : Prop :=
  QC2.QuarterPolarB →
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → QC2.IsPolarOn ED (Hgen QM.T) i₀ →
    IsQuarterActive QM S3 ED (QC2.galOrbit ED i₀) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
    ∀ (kQ : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ),
      qWinField QM.T Q kQ c ∈ quarterUQ ED (QC2.galOrbit ED i₀) Q →
      KernelT QM.T Q (qWinField QM.T Q kQ c) →
      (∀ s ∈ QC2.galOrbit ED i₀, ∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (Ω : Type) [Field Ω]
        (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω) (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
        (w : Valuation Ω Γ), SDatum QM.T Q κ ι ψb w → w (ψb (lamT ED s κ (qWinField QM.T Q kQ c))) ≤ 1) →
      ∀ n < ⌊QM.T.A.mass * Q⌋₊, ∀ l : Fin 3,
        ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
          ∑ u ∈ Finset.Icc ⌈(Q : ℝ) * QM.T.startOf a⌉ (⌊(Q : ℝ) * QM.T.endOf a⌋ + (kQ : ℤ)),
            c a u * MvPolynomial.C ((zeta Q ^ n) ^ u) = 0

end Sep

end S45

end Circle
