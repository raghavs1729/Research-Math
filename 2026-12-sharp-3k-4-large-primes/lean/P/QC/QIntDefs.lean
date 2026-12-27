import P.QC.QC2Integral
import P.QC.QC2IntegralA
import P.QC.QBStep

/-!
# QC/QIntDefs — frozen sub-statements for `lem:w3-integral` (`QC2.QuarterIntegral`)

Source: `w3-orbit.tex` l.188–205. Each `def … : Prop` below is one independent piece of the proof; the proofs are in
`QInt*.lean` (one file per piece), the assembly in `QIntMain.lean`.

Notation: `F = FT = Frac ℂ(P)[T,T⁻¹]`, `ψ = psiK`, `G = GF` the grid matrix over `F`, `x = G(T)ᵗ P`.

* (I2a) `PDerExists`: the derivations `∂_{P_c}` of `F` (`∂T = 0`), preserving every valuation ring trivial on `ℂ(P)`.
* (I2b) `JacIdentity`: `ω · d_P h = τ(h) · Gᵗ` for `h` in the substituted span of `H` (differentiate `ω h = 0`).
* (I2c) `EigenRoot`: over any field `L ⊇ ℂ(z,x)` with the eigenforms carried by `κ : K̄ → L`: if `ω M = τ(h)` for
  `h ∈ ker ω` then `det(M − λ_s(h)) = 0` whenever `d_s ≠ 0`.
* (I5a) `PivotBasis`: a subspace of `Kⁿ` has an integral basis in reduced echelon form (any valuation).
* (I5b) `InactivePoly`: `∏_{s ∉ Δ}(X − λ_s(Y))` has coefficients in `ℂ(z,x)` for `Y ∈ H` (`Δ` a Galois orbit).
* (I5c) `InactiveRegular`: `lem:w3-polar`(c), uniqueness: every `λ_s`, `s ≠ i₀`, is regular on regular sections of
  `ℋ_𝒪` (from `lem:w3-polar`(a),(b)).
* (I5d) `RegOfVal`: an element of `ℂ(s,v,t)` of valuation `≤ 1` is regular (`RegRed`).
* (I5e) `ChartCompare`: at a place of `F` over a point of `𝒮` (`v(T) = 1`, `v(det G) < 1`), elements of `ℂ(z,x)` regular
  in the chart `polarSubE` are integral after substitution.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace Circle.QInt

open QC2

variable {m₁ m₂ m₃ : ℕ}

/-- the grid matrix `G(T)` over `F` -/
def GF (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FT m₁ m₂ m₃) :=
  Matrix.of fun a' a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (gLaurent QM.T Q a' a)

/-- `T` in `F` -/
def TF : FT m₁ m₂ m₃ :=
  algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T 1)

/-- constants `ℂ(P) → F` -/
def cF (c : Fp m₁ m₂ m₃) : FT m₁ m₂ m₃ :=
  algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.C c)

/-- `λ_s` on vectors over a field `L`, the eigenforms carried by `κ : K̄ → L` -/
def lamL {T : Trio m₁ m₂ m₃} (ED : EigenData T) {L : Type} [Field L] (κ : Kbar m₁ m₂ m₃ →+* L)
    (s : Fin ED.n) (h : Idx m₁ m₂ m₃ → L) : L :=
  ∑ a, h a * κ (ED.lam s (fun b => if a = b then 1 else 0))

/-- the derivations `∂_{P_c}` of `F`: additive, Leibniz, `∂T^n = 0`, `∂(ℂ) = 0`, `∂_c P_a = δ_{ac}`, and they preserve
the valuation ring of every valuation of `F` trivial on `ℂ(P)` -/
structure IsPDer (δ : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃ → FT m₁ m₂ m₃) : Prop where
  add : ∀ c f g, δ c (f + g) = δ c f + δ c g
  mul : ∀ c f g, δ c (f * g) = f * δ c g + g * δ c f
  T : ∀ c (n : ℤ), δ c (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T n)) = 0
  const : ∀ c (k : ℂ), δ c (cF (algebraMap ℂ (Fp m₁ m₂ m₃) k)) = 0
  var : ∀ c a, δ c (cF (pvec a)) = if a = c then 1 else 0
  int : ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation (FT m₁ m₂ m₃) Γ),
    (∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) → ∀ c f, w f ≤ 1 → w (δ c f) ≤ 1

/-- **(I2a)** -/
def PDerExists : Prop :=
  ∀ m₁ m₂ m₃ : ℕ, ∃ δ : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃ → FT m₁ m₂ m₃, IsPDer δ

/-- **(I2b)** `ω · d_P h = τ(h) · Gᵗ` -/
def JacIdentity : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (δ : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃ → FT m₁ m₂ m₃), IsPDer δ →
    ∀ h ∈ substSpan (psiK QM Q hG) (Hgen QM.T),
      (Matrix.of fun v w => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (Wl QM Q v w)) *
          (Matrix.of fun a c => δ c (h a)) =
        (Matrix.of fun u v => ∑ w, h w * QM.T.tauZ
            (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T (Q : ℤ))) w u v) *
          (GF QM Q).transpose

/-- **(I2c)** eigenvalues of a matrix representing `A_h` -/
def EigenRoot : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T) (L : Type) [Field L] [CharZero L]
    [Algebra (Kzx m₁ m₂ m₃) L] (κ : Kbar m₁ m₂ m₃ →+* L),
    (∀ y : Kzx m₁ m₂ m₃, κ (algebraMap _ (Kbar m₁ m₂ m₃) y) = algebraMap _ L y) →
    ∀ h ∈ kerF L T, ∀ M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L,
      contract (T.tauZ (zF L T)) (xF L T) * M = contract (T.tauZ (zF L T)) h →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → (M - lamL ED κ s h • (1 : Matrix _ _ L)).det = 0

/-- **(I5a)** integral reduced echelon basis of a subspace -/
def PivotBasis : Prop :=
  ∀ {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    {n : Type} [Fintype n] [DecidableEq n] (U : Submodule K (n → K)),
    ∃ (r : ℕ) (Y : Fin r → n → K) (a : Fin r → n), (∀ j, Y j ∈ U) ∧ (∀ j i, w (Y j i) ≤ 1) ∧
      (∀ i j, Y j (a i) = if i = j then 1 else 0) ∧ ∀ u ∈ U, u = ∑ j, u (a j) • Y j

/-- **(I5b)** the polynomial of the inactive eigenvalues is rational -/
def InactivePoly : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T), (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n,
    ∀ Y ∈ Hgen T, ∃ p : Polynomial (Kzx m₁ m₂ m₃), p.Monic ∧
      p.map (algebraMap _ (Kbar m₁ m₂ m₃)) =
        ∏ s ∈ Finset.univ.filter (fun s => s ∉ galOrbit ED i₀),
          (Polynomial.X - Polynomial.C (ED.lam s (toBar Y)))

/-- **(I5c)** `lem:w3-polar`(c), uniqueness of the polar form -/
def InactiveRegular : Prop :=
  QuarterPolarExists → QuarterPolarB →
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (_SD : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, IsPolarOn ED (Hgen QM.T) i₀ →
    ∀ s : Fin ED.n, s ≠ i₀ → ∀ Y', RegSecE (Hgen QM.T) Y' → val (lamΩ ED s (fun a => φ (Y' a))) ≤ 1

/-- **(I5d)** valuation `≤ 1` in the chart means regular -/
def RegOfVal : Prop :=
  ∀ (m₁ m₂ m₃ : ℕ) (f : Kst m₁ m₂ m₃), val (φ f) ≤ 1 → ∃ g, RegRed f g

/-- **(I5e)** the chart at a point of `𝒮` -/
def ChartCompare : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation (FT m₁ m₂ m₃) Γ),
    (∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) → w TF = 1 → w (GF QM Q).det < 1 →
    ∀ f : Kzx m₁ m₂ m₃, (∃ g, RegRed (ι f) g) → w (psiK QM Q hG f) ≤ 1

end Circle.QInt
