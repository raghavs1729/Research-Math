import P.Circle.QActiveStatements
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Circle/Q24Statements — QUARTER Q24: `deg ℋ ≥ 0` and `deg 𝒰_Q ≥ 0` (orbit.md l.57–116)

The bundle is described without sheaf theory, by the Plücker formula on `ℙ¹_T`
over the constant field `ℂ(p)`:
* `𝒟` is split with coordinate `v` allowed powers `T^u`, `⌈Q b_v⌉ ≤ u ≤ ⌊Q e_v⌋` (orders `≥ Q B_v` at
  `0`, `≥ −Q E_v` at `∞`, regular elsewhere).
* A subspace is given by the substituted polynomial fields `Y(T^Q, G(T)ᵗ p)` (`substLaurent`, entries in
  `ℂ(p)[T, T⁻¹]`). Its saturation `𝒲 ⊆ 𝒟` has `deg 𝒲 = min_I (ord₀ ω_I − Σ_{v∈I} Q B_v) +
  min_I (Σ_{v∈I} Q E_v − deg ω_I)` for any Laurent basis `w` of the generic fibre whose Plücker
  coordinates `ω_I` have unit gcd in `ℂ(p)[T, T⁻¹]` (then no finite place other than `0` contributes).
  `ord₀`, `deg` are the least and largest exponent.
* `DegNonneg Q S`: some such basis exists and the degree is `≥ 0`.
-/

open MvPolynomial LaurentPolynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)

/-- entry `(a', a)` of `G(T)` (closed digits) -/
def gLaurent (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a' a : Idx m₁ m₂ m₃) :
    LaurentPolynomial (Fp m₁ m₂ m₃) :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q (fun _ => true) a,
      LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃)
        (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q (fun _ => true) (listOf a) u)) * LaurentPolynomial.T u
  else 0

/-- `f(T^Q, G(T)ᵗ p)` -/
def substLaurent (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    LaurentPolynomial (Fp m₁ m₂ m₃) :=
  aeval (fun o => Option.elim o (LaurentPolynomial.T (Q : ℤ)) fun a =>
    ∑ a', LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃)
      (MvPolynomial.X a' : MvPolynomial (Idx m₁ m₂ m₃) ℂ)) * gLaurent T Q a' a) f

/-- the generic fibre field `ℂ(p)(T)` -/
abbrev FT (m₁ m₂ m₃ : ℕ) := FractionRing (LaurentPolynomial (Fp m₁ m₂ m₃))

/-- least and largest exponent -/
def ordZero (f : LaurentPolynomial (Fp m₁ m₂ m₃)) : ℤ :=
  if h : f.coeff.support.Nonempty then f.coeff.support.min' h else 0
def degTop (f : LaurentPolynomial (Fp m₁ m₂ m₃)) : ℤ :=
  if h : f.coeff.support.Nonempty then f.coeff.support.max' h else 0

/-- Plücker coordinate `ω_I` of a family `w` of `r` vectors -/
def plucker {r : ℕ} (w : Fin r → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃))
    (I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r}) : LaurentPolynomial (Fp m₁ m₂ m₃) :=
  (Matrix.of fun j k : Fin r => w j (I.1.equivFin.symm (k.cast I.2.symm))).det

/-- the saturation of the span of the substituted fields `S` has degree `≥ 0` -/
def DegNonneg (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (S : Set (Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)) : Prop :=
  let toFT := algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
  ∃ (r : ℕ) (w : Fin r → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃)),
    Submodule.span (FT m₁ m₂ m₃) (Set.range fun j a => toFT (w j a)) =
      Submodule.span (FT m₁ m₂ m₃) ((fun Y a => toFT (substLaurent T Q (Y a))) '' S) ∧
    LinearIndependent (FT m₁ m₂ m₃) (fun j a => toFT (w j a)) ∧
    (∀ q : LaurentPolynomial (Fp m₁ m₂ m₃), (∀ I, q ∣ plucker w I) → IsUnit q) ∧
    ∀ I I', plucker w I ≠ 0 → plucker w I' ≠ 0 →
      0 ≤ (ordZero (plucker w I) - ∑ v ∈ I.1, ⌈(Q : ℝ) * T.startOf v⌉) +
        (∑ v ∈ I'.1, ⌊(Q : ℝ) * T.endOf v⌋ - degTop (plucker w I'))

end Circle
