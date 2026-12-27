import P.Circle.QActiveStatements
import P.Circle.ValStatements

/-!
# Circle/Q29Statements — QUARTER Q29: a section seen by every active eigenform (mixednorm (3))

Conventions:
* Sections in `(T, p)` are coefficient arrays `c a u ∈ ℂ[p]` (`p` indexed like `x`), with field
  `Y_a(T, x) = Σ_u c a u (p(T,x)) T^u` (`fieldXRange`, as `Trio.fieldX` but over an explicit range of
  powers, since Q29 allows powers up to `E_a + k_Q + O(1)`); all digits closed.
* Eigenforms are transported along `z = T^Q` by any ring map `ι : K̄ → K̄` with
  `ι(f(z,x)) = f(T^Q, x)` on polynomials (`IsSubstLift`): `ℓ^ι(Y) = Σ_a ι(ℓ(e_a)) Y_a`. Different `ι`
  permute `Δ`; the statement quantifies over all of them.
-/

open MvPolynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `ι` lifts the substitution `z ↦ T^Q` -/
def IsSubstLift (Q : ℕ) (ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) : Prop :=
  ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ι (polyBar f) = polyBar (substTQ Q f)

/-- the field of a section over the powers `lo a … hi a` -/
def fieldXRange (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃ :=
  fun a => ∑ u ∈ Finset.Icc (lo a) (hi a),
    aeval (T.pOfX Q (fun _ => true)) (c a u) * Trio.varT ^ u

/-- **Q29** (QUARTER mixednorm l.228–330): for `0 < ε < η` and large admissible `Q` there is a
section of `𝒰_Q` with coefficients of degree `≤ C` in `p`, powers in `[⌈Q b_a⌉, ⌊Q e_a⌋ + ⌊εQ⌋ + C]`,
on which every transported active eigenform is nonzero. -/
abbrev quarter_sectionStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hQU : QuarterUnitaryRankBound) (QM : QuarterModel m₁ m₂ m₃)
    (S3 : S3Data QM.T) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ),
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ (C q₀ Q₀ : ℕ), 0 < q₀ ∧
      ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      let lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉
      let hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + ⌊ε * Q⌋ + C
      ∃ c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
        (∀ a u, (c a u).totalDegree ≤ C) ∧
        fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q ∧
        ∀ ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsSubstLift Q ι → ∀ s ∈ Δ,
          ∑ a, ι (ED.lam s (Pi.single a 1)) *
            algebraMap (Kzx m₁ m₂ m₃) _ (fieldXRange QM.T Q lo hi c a) ≠ 0

end Circle
