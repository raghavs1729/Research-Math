import P.Circle.ValStatements
import P.Circle.QActiveStatements

/-!
# Circle/NormStatements — B4.8 norm count and QUARTER Q30 norm estimate (5)

The bundle `𝒰_Q` of the proofs is not needed for the *statements*: with a
polynomial family `Y_j` spanning `𝒰` over `ℂ(z,x)` and indeterminates `c_j`, put
`N(c) = ∏_{ℓ∈Δ} ℓ(Σ c_j Y_j) ∈ K̄[c]`. `DividesPow L Y Δ k` says `L ∣ N^k` in `ℂ(z)[x][c]`: there are
`g(z) ≠ 0` and `R ∈ ℂ[z,x][c]` with `g·N^k = L·R` (in `K̄[c]`).
-/

open MvPolynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `N(c) = ∏_{s∈Δ} Σ_j c_j ℓ_s(Y_j)` -/
def normPoly {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) {r : ℕ}
    (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    MvPolynomial (Fin r) (Kbar m₁ m₂ m₃) :=
  ∏ s ∈ Δ, ∑ j, MvPolynomial.C (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a))) *
    MvPolynomial.X j

/-- `L ∣ N^k` in `ℂ(z)[x][c]` -/
def DividesPow {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) {r : ℕ}
    (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (k : ℕ) : Prop :=
  ∃ (g : Polynomial ℂ) (R : MvPolynomial (Fin r) (MvPolynomial (ZX m₁ m₂ m₃) ℂ)), g ≠ 0 ∧
    MvPolynomial.C (polyBar (Polynomial.aeval (X none) g)) * normPoly ED Δ Y ^ k =
      MvPolynomial.C (polyBar L) * MvPolynomial.map (algebraMap _ _ |>.comp
        (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))) R

/-- `Y` is a polynomial spanning family of `𝒰` -/
def SpansWith {r : ℕ} (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  Submodule.span _ (Set.range fun j a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) = 𝒰

/-- **Q30** norm estimate (5) at one quarter (QUARTER mixednorm l.332–407): `L ∣ N^b` for a spanning
family of `𝒰` ⟹ `w(L) ≤ b a` (`a = 1/4`). -/
abbrev quarter_normEstimateStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hQU : QuarterUnitaryRankBound) (QM : QuarterModel m₁ m₂ m₃)
    (S3 : S3Data QM.T) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    {r : ℕ} (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hY : SpansWith (quarterU ED Δ) Y)
    (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hL : LaurentPrimitive L) (hLE : aeval genE (atOne L) ≠ 0)
    (b : ℕ) (hdiv : DividesPow ED Δ Y L b),
    width QM.T 1 L ≤ b * QM.T.A.mass

end Circle
