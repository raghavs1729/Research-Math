import P.S45.OnePoleMM
import P.S45.TangentE

/-!
# S45/OnePoleDefs — frozen statements for the one-pole grid (w2-a7.tex l.652–664): G0, block I, block P

Setting: a trio `T`, order `Q`, closed pattern `cl` (Theorem A: `clA = ![true, true, false]`).
`F = FTA = Frac ℂ(p)[T, T⁻¹]` (the same type as `FT` of `Circle/Q24Statements.lean`).

* G0 definitions: `gridL`, `GA` (the grid matrix `G(T)`, entries as `Trio.Gmat`), `TF`, `cF`, `cC`, `pF`, `xA`
  (`x = G(T)ᵗ p`), `substA` (`f ↦ f(T^Q, G(T)ᵗ p)`), `IsSectionField` (`Y(T^Q, Gᵗp) = Σ_u c_{a,u}(p) T^u`),
  `BandVanish` (the section vanishes at the band `aQ − L < n ≤ aQ`, w2-a6.tex l.663, l.830), `lamHat`.
* **FROZEN G0: `GridNondeg`** — `det G ≠ 0` and the substitution is injective, at every large admissible `Q`.
* **FROZEN block I: `IntegralOffS`** — `λ_s(Y)(T^Q, Gᵗp)` has valuation `≤ 1` at every valuation, trivial on
  `ℂ(p)`, not centred at a point `T_n`, `n ∈ 𝒮 = {1..⌊aQ⌋ − L}`.
* **FROZEN block S: `SimplePoleS`** — at a valuation centred at `T_n`, `n ∈ 𝒮`: `w((T − T_n) λ_s(Y)) ≤ 1`.
* **FROZEN block P: `PoleAtS`** — at the points of `𝒮`: a place `P_*` of `𝕃`, unramified over `z = 1`, and a
  section such that `λ_{s₀}(Y)` is regular at the valuations not over `P_*` and has a pole at one over `P_*`.
  Named inputs for its proof: `PolarEHyp` (here) and the valuation form of `lem:w2-polar` (b) (to be named by the
  owner of block P).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

/-- `F = Frac ℂ(p)[T, T⁻¹]` -/
abbrev FTA (m₁ m₂ m₃ : ℕ) := FractionRing (LaurentPolynomial (Fp m₁ m₂ m₃))

/-- the closed pattern of Theorem A -/
def clA : Fin 3 → Bool := ![true, true, false]

/-- `T` in `F` -/
def TF : FTA m₁ m₂ m₃ :=
  algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃) (LaurentPolynomial.T 1)

/-- constants `ℂ(p) → F` -/
def cF : Fp m₁ m₂ m₃ →+* FTA m₁ m₂ m₃ :=
  (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)).comp LaurentPolynomial.C

/-- constants `ℂ → F` -/
def cC : ℂ →+* FTA m₁ m₂ m₃ := cF.comp (algebraMap ℂ (Fp m₁ m₂ m₃))

/-- `p_a` in `F` -/
def pF (a : Idx m₁ m₂ m₃) : FTA m₁ m₂ m₃ :=
  cF (algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃) (X a))

section grid

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)

/-- entry `(a', a)` of `G(T)` as a Laurent polynomial (as `Trio.Gmat`) -/
def gridL (a' a : Idx m₁ m₂ m₃) : LaurentPolynomial (Fp m₁ m₂ m₃) :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q cl a,
      LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃)
        (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q cl (listOf a) u)) * LaurentPolynomial.T u
  else 0

/-- the grid matrix `G(T)` over `F` -/
def GA : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FTA m₁ m₂ m₃) :=
  Matrix.of fun a' a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃) (gridL T Q cl a' a)

/-- `x_a = Σ_{a'} p_{a'} G_{a' a}` -/
def xA (a : Idx m₁ m₂ m₃) : FTA m₁ m₂ m₃ := ∑ a', pF a' * GA T Q cl a' a

/-- the substitution `f ↦ f(T^Q, G(T)ᵗ p)` -/
def substA : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* FTA m₁ m₂ m₃ :=
  eval₂Hom cC fun o => Option.elim o (TF ^ Q) (xA T Q cl)

/-- `Y` is the field of the section `c`: `Y_a(T^Q, Gᵗp) = Σ_u c_{a,u}(p) T^u` over the digits of `a` -/
def IsSectionField (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Prop :=
  ∀ a, substA T Q cl (Y a) =
    ∑ u ∈ T.digitsOfArc Q cl a, cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * TF ^ u

/-- the section `c` vanishes at the band points `T_n`, `⌊aQ⌋ − L < n ≤ ⌊aQ⌋` (all outputs zero) -/
def BandVanish (L : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Prop :=
  ∀ n ∈ Finset.Ioc (⌊T.A.mass * Q⌋₊ - L) ⌊T.A.mass * Q⌋₊, ∀ a,
    ∑ u ∈ T.digitsOfArc Q cl a, c a u * MvPolynomial.C ((zeta Q ^ (n : ℤ)) ^ u) = 0

end grid

/-- `λ_s(Y)` for a polynomial field `Y` -/
def lamHat {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Kbar m₁ m₂ m₃ :=
  ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))

/-- **FROZEN (G0): the grid is nondegenerate and the substitution injective** at every large admissible order -/
def GridNondeg : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧
    ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
      (GA MM.T Q clA).det ≠ 0 ∧ Function.Injective (substA MM.T Q clA)

/-- **FROZEN (block I): integrality off `𝒮`** (w2-a7.tex l.652–655; Theorem A form of `lem:w3-integral`,
`QInt.integral_offS`). For a polynomial kernel field `Y` that is the field of a section `c ∈ GammaSet` (twist `k`)
vanishing on the band, a field `Ω ⊇ F` carrying the eigenforms (`ψb` over the substitution), and a valuation `w`
of `Ω` trivial on `ℂ(p)`: if `w(T) ≠ 1` or `w(T − T_n) = 1` for all `n ∈ 𝒮 = {1..⌊aQ⌋ − L}`, then
`w(λ_s(Y)) ≤ 1` for every `s` with `d_s ≠ 0`. -/
def IntegralOffS : Prop :=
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
      (w (ι TF) ≠ 1 ∨ ∀ n ∈ Finset.Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) = 1) →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → w (ψb (lamHat ED s Y)) ≤ 1

/-- **FROZEN (block S): at most simple poles at the points of `𝒮`** (w2-a7.tex l.655–657; `det G_i` has a simple
zero at `T_n`, `lem:w2-inputs`). Same data as block I; at a valuation centred at `T_n`, `n ∈ 𝒮`:
`w((T − T_n) λ_s(Y)) ≤ 1` for every `s` with `d_s ≠ 0`. -/
def SimplePoleS : Prop :=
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
      ∀ n ∈ Finset.Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1 →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → w (ι (TF - cC (zeta Q ^ n)) * ψb (lamHat ED s Y)) ≤ 1

/-- named input of block P: the polar pair on `E`, part (a), at every positive active orbit -/
def PolarEHyp : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → PolarE MM S3 ED Δ

/-- **FROZEN (block P): the pole at the points of `𝒮`** (w2-a7.tex l.655–660; `lem:w2-polar`). At a matched
minimum, for `s₀` in the positive active orbit: there are `L`, `dF` such that at every large admissible `Q` there
are a place `P_*` of `𝕃 = LField ED s₀`, unramified over `z = 1`, and a polynomial kernel field `Y`, the field of
a section `c ∈ GammaSet` vanishing on the band, with
* (P1) for every `(Ω, ι, ψb, w)` as in block I centred at a point of `𝒮` (`w(T − T_n) < 1`, some `n ∈ 𝒮`) and not
  over `P_*` (some `x ∈ O_{P_*}` has `w(ψb x) > 1`): `w(λ_{s₀}(Y)) ≤ 1`;
* (P2) some `(Ω, ι, ψb, w)` as in block I over `P_*` (`w(ψb x) ≤ 1` on `O_{P_*}`) has `w(λ_{s₀}(Y)) > 1`. -/
def PoleAtS : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ∀ s₀ ∈ Δ,
    (∀ Y, PolyKernelField MM.T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃) →
    ∃ L dF q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∃ Ps : CirclePlan.Curve.Place (LField ED s₀), Ps.ord (zL ED s₀ - 1) = 1 ∧
    ∃ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
      (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k ∧ BandVanish MM.T Q clA L c ∧ PolyKernelField MM.T Y ∧
      IsSectionField MM.T Q clA Y c ∧
      (∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
        (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA MM.T Q clA f)) →
        ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
        (∃ n ∈ Finset.Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
        (∃ x : LField ED s₀, x ∈ Ps.1 ∧ 1 < w (ψb (x : Kbar m₁ m₂ m₃))) →
        w (ψb (lamHat ED s₀ Y)) ≤ 1) ∧
      ∃ (Ω : Type) (_ : Field Ω) (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
        (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (w : Valuation Ω Γ),
        (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA MM.T Q clA f)) ∧
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) ∧
        (∀ x : LField ED s₀, x ∈ Ps.1 → w (ψb (x : Kbar m₁ m₂ m₃)) ≤ 1) ∧
        1 < w (ψb (lamHat ED s₀ Y))

end Sep

end S45

end Circle
