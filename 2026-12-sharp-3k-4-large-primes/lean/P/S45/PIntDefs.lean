import P.S45.OnePoleDefs

/-!
# S45/PIntDefs — block I of the one-pole grid (integrality off `𝒮`): corrected statement and the pieces

Source: `w2-a7.tex` l.652–655 (power cover, "One pole"), `w2-a6.tex` l.868–872. Port of the quarter's integrality
program `Circle.QInt.*` (`wall/lean/P/QC/QInt*.lean`).

## Statement finding (exact difference to the frozen `Sep.IntegralOffS`)

`Sep.gridL` (as `Trio.gAt`) has the row exponent `j`, `0 ≤ j < m`; the source has `j − 1` (`w2-a6.tex`, eq. `w2-G`).
With the exponent `j` the zeros of `det G_l` are `ζ^n`, `0 ≤ n < R_l` (`R_l` = number of digits of list `l` minus
`m_l`; `QC/GridDetCore.lean`, `det_G_eq_zero_iff`), so `T = 1` (`n = 0`, i.e. `s = Q` of the `Ω'`-range of
`Trio.GammaSet`) is a zero of `det G`, lying neither in `𝒮 = {1..⌊aQ⌋ − L}` nor in the band `(⌊aQ⌋ − L, ⌊aQ⌋]`. At
`T = 1` all input sums vanish, the `Ω'`-condition of `GammaSet` at `s = Q` is vacuous, and nothing makes the
parameter-frame Jacobian regular there. The frozen `IntegralOffS` does not exclude valuations centred at `T = 1`.

`IntegralOffS0` below is `IntegralOffS` word for word except that the hypothesis on the valuation reads
`∀ n ∈ Finset.Icc 0 (⌊aQ⌋ − L)` instead of `∀ n ∈ Finset.Icc 1 (⌊aQ⌋ − L)`: valuations centred at `T = 1` are
excluded as well.

## Pieces (each a `def … : Prop`, proved in `PInt*.lean`)

* `PDerExists` (`PIntDer.lean`): the derivations `∂_{p_c}` of `F`, preserving valuation rings trivial on `ℂ(p)`.
* `EigenRoot` (`PIntEigen.lean`): eigenvalues of a matrix representing `A_h`.
* `KerA`, `JacA` (`PIntJac.lean`): `ω(x) h = 0` and `ω · d_p h = τ(h) · Gᵗ` after the substitution.
* `GridData` (`PIntGrid.lean`): the frames of `G` at `0`, `∞` and the factorization of the list determinants.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace PInt

open Sep

variable {m₁ m₂ m₃ : ℕ}

/-- `λ_s` on vectors over a field `L`, the eigenforms carried by `κ : K̄ → L` -/
def lamL {T : Trio m₁ m₂ m₃} (ED : EigenData T) {L : Type} [Field L] (κ : Kbar m₁ m₂ m₃ →+* L)
    (s : Fin ED.n) (h : Idx m₁ m₂ m₃ → L) : L :=
  ∑ a, h a * κ (ED.lam s (fun b => if a = b then 1 else 0))

/-- the derivations `∂_{p_c}` of `F`: additive, Leibniz, `∂T^n = 0`, `∂(ℂ) = 0`, `∂_c p_a = δ_{ac}`, and they
preserve the valuation ring of every valuation of `F` trivial on `ℂ(p)` -/
structure IsPDer (δ : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ → FTA m₁ m₂ m₃) : Prop where
  add : ∀ c f g, δ c (f + g) = δ c f + δ c g
  mul : ∀ c f g, δ c (f * g) = f * δ c g + g * δ c f
  T : ∀ c (n : ℤ), δ c (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃) (LaurentPolynomial.T n)) = 0
  const : ∀ c (k : ℂ), δ c (cC k) = 0
  var : ∀ c a, δ c (pF a) = if a = c then 1 else 0
  int : ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation (FTA m₁ m₂ m₃) Γ),
    (∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) → ∀ c f, w f ≤ 1 → w (δ c f) ≤ 1

/-- the derivations exist -/
def PDerExists : Prop :=
  ∀ m₁ m₂ m₃ : ℕ, ∃ δ : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ → FTA m₁ m₂ m₃, IsPDer δ

/-- eigenvalues of a matrix representing `A_h` (verbatim `QInt.EigenRoot`) -/
def EigenRoot : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T) (L : Type) [Field L] [CharZero L]
    [Algebra (Kzx m₁ m₂ m₃) L] (κ : Kbar m₁ m₂ m₃ →+* L),
    (∀ y : Kzx m₁ m₂ m₃, κ (algebraMap _ (Kbar m₁ m₂ m₃) y) = algebraMap _ L y) →
    ∀ h ∈ kerF L T, ∀ M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L,
      contract (T.tauZ (zF L T)) (xF L T) * M = contract (T.tauZ (zF L T)) h →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → (M - lamL ED κ s h • (1 : Matrix _ _ L)).det = 0

/-- a polynomial kernel field stays in the kernel after the substitution: `ω(T^Q, Gᵗp) · Y(T^Q, Gᵗp) = 0` -/
def KerA : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ), PolyKernelField T Y →
    (contract (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA T Q cl)).mulVec (fun a => substA T Q cl (Y a)) = 0

/-- the Jacobian identity `ω · d_p h = τ(h) · Gᵗ` for `h = Y(T^Q, Gᵗp)` -/
def JacA : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)
    (δ : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ → FTA m₁ m₂ m₃), IsPDer δ →
    ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField T Y →
      contract (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA T Q cl) *
          (Matrix.of fun a c => δ c (substA T Q cl (Y a))) =
        contract (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (fun a => substA T Q cl (Y a)) *
          (GA T Q cl).transpose

/-- the grid matrix `G(T)` over the Laurent polynomials -/
def GLm (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)) :=
  Matrix.of fun a' a => gridL T Q cl a' a

/-- the linear factor `T − ζ^n` -/
def linF (m₁ m₂ m₃ : ℕ) (Q : ℕ) [NeZero Q] (n : ℕ) : LaurentPolynomial (Fp m₁ m₂ m₃) :=
  LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n))

/-- **the grid at a matched minimum** (closed pattern `clA`), at every large admissible order: the digits of
every arc are an interval `[B_a, E_a]`; `G` has a frame at `0` (`G · diag(T^{-B}) A₀ = d₀`, `A₀` and `d₀` regular at
`0`, `d₀(0) ≠ 0`) and at `∞`; and for every `n₀` there is `A` with `G A = π d`, `d` a monomial times a product of
factors `T − ζ^n`, `n < ⌊aQ⌋`, `n ≠ n₀`, and `π = 1` or `π = T − ζ^{n₀}` (`n₀ < ⌊aQ⌋`): the zeros of the list
determinants are simple and lie in `{ζ^n : n < ⌊aQ⌋}`. -/
def GridData : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧
    ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∃ Bz Ez : Idx m₁ m₂ m₃ → ℤ,
      (∀ a, MM.T.digitsOfArc Q clA a = Finset.Icc (Bz a) (Ez a)) ∧
      (∃ (A0 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)))
          (d0 : LaurentPolynomial (Fp m₁ m₂ m₃)),
        GLm MM.T Q clA * (Matrix.of fun a b => LaurentPolynomial.T (-Bz a) * A0 a b) = d0 • 1 ∧
        (∀ a b, ∀ k ∈ (A0 a b).coeff.support, (0 : ℤ) ≤ k) ∧ (∀ k ∈ d0.coeff.support, (0 : ℤ) ≤ k) ∧ d0.coeff 0 ≠ 0) ∧
      (∃ (Ai : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)))
          (di : LaurentPolynomial (Fp m₁ m₂ m₃)),
        GLm MM.T Q clA * (Matrix.of fun a b => LaurentPolynomial.T (-Ez a) * Ai a b) = di • 1 ∧
        (∀ a b, ∀ k ∈ (Ai a b).coeff.support, k ≤ (0 : ℤ)) ∧ (∀ k ∈ di.coeff.support, k ≤ (0 : ℤ)) ∧ di.coeff 0 ≠ 0) ∧
      ∀ n₀ : ℕ, ∃ (A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)))
          (π : LaurentPolynomial (Fp m₁ m₂ m₃)) (c : Fp m₁ m₂ m₃) (k : ℤ) (e : ℕ → ℕ),
        GLm MM.T Q clA * A =
          (π * (LaurentPolynomial.C c * LaurentPolynomial.T k *
            ∏ n ∈ (Finset.range ⌊MM.T.A.mass * Q⌋₊).erase n₀, linF m₁ m₂ m₃ Q n ^ e n)) • 1 ∧
        c ≠ 0 ∧ (π = 1 ∨ (n₀ < ⌊MM.T.A.mass * Q⌋₊ ∧ π = linF m₁ m₂ m₃ Q n₀))

/-- **block I, corrected form** (see the statement finding in the header): `Sep.IntegralOffS` with the points
`n ∈ {0..⌊aQ⌋ − L}` excluded (the frozen statement excludes `{1..⌊aQ⌋ − L}`). -/
def IntegralOffS0 : Prop :=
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
      (w (ι TF) ≠ 1 ∨ ∀ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) = 1) →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → w (ψb (lamHat ED s Y)) ≤ 1

end PInt

end S45

end Circle
