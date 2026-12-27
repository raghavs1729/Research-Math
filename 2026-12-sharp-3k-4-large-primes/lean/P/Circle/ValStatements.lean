import P.Circle.ActiveStatements
import P.Circle.S45Statements
import Mathlib.RingTheory.Valuation.Basic

/-!
# Circle/ValStatements — B4.5 (ramification), B4.9 (pole-order bound), B4.10(a) (Puiseux regularity)

Valuations on `K̄` take values in `Γ = ℚᵐ⁰ = WithZero (Multiplicative ℚ)` (an
extension of a discrete valuation to an algebraic extension has value group in `ℚ`); `v x = exp(−ord x)`,
so `ord x ≥ k` is `v x ≤ v(P)^k`.
* `IsPadicExt P v`: `v` restricted to `ℂ[z,x]` is the `P`-adic order (`v(Pⁿ r) = exp(−n)` for `P ∤ r`);
  for `P = z − z₀` this is the `(z−z₀)`-adic Gauss valuation, trivial on `ℂ(x)`.
* `InInertia v σ`: `σ` preserves `v` and acts trivially on the residue field.
* `PosPlaneAt MM S3 ED Δ 𝒰`: `𝒰` is one of the positive planes produced by B3.17 (one admissible `Q`
  with its twist `k` at a gap), so `P(z)` = polynomial fields of such a `𝒰`.
* Restriction: B4.5 is stated for `P ∈ ℂ[z,x]` irreducible (the source allows `P` over `\overline{ℂ(z)}`);
  this is the case used in B4.9 and B4.11 (`D` irreducible over `ℂ(z)`). B4.10 (b), (c) (the
  substitution `x_j = z^{b_j} X_j` with real `b`) are not stated.
-/

open MvPolynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- value group `ℚᵐ⁰` -/
abbrev Γq := WithZero (Multiplicative ℚ)

/-- `exp(−q)` -/
def expNeg (q : ℚ) : Γq := ((Multiplicative.ofAdd (-q) : Multiplicative ℚ) : Γq)

/-- polynomials of `ℂ[z,x]` in `K̄` -/
def polyBar (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Kbar m₁ m₂ m₃ :=
  algebraMap (Kzx m₁ m₂ m₃) _ (algebraMap _ _ f)

/-- `v` extends the `P`-adic order of `ℂ[z,x]` -/
def IsPadicExt (P : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (v : Valuation (Kbar m₁ m₂ m₃) Γq) : Prop :=
  ∀ (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (n : ℕ), r ≠ 0 → ¬ P ∣ r → v (polyBar (P ^ n * r)) = expNeg n

/-- `σ` lies in the inertia group of `v` -/
def InInertia (v : Valuation (Kbar m₁ m₂ m₃) Γq) (σ : Kbar m₁ m₂ m₃ ≃ₐ[Kzx m₁ m₂ m₃] Kbar m₁ m₂ m₃) :
    Prop :=
  (∀ x, v (σ x) = v x) ∧ ∀ x, v x ≤ 1 → v (σ x - x) < 1

/-- `𝒰` is a positive plane produced by B3.17 for one admissible `Q` -/
def PosPlaneAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Prop :=
  ∃ (dF L q₀ Q k : ℕ) (η : ℝ) (_ : NeZero Q), 0 < η ∧ 0 < q₀ ∧ Admissible q₀ Q ∧ η * Q ≤ k ∧
    let cl : Fin 3 → Bool := ![true, true, false]
    𝒰 = MM.T.posPlane S3.Rsp Q cl L dF k ∧
    MM.T.GammaSpan S3.Rsp Q cl L dF (k - ⌈η * Q⌉₊) = MM.T.GammaSpan S3.Rsp Q cl L dF k ∧
    𝒰 ≠ ⊥ ∧ 𝒰 ≤ Hgen MM.T ∧ ED.active 𝒰 = ↑Δ

/-- `d_i P(g) = Σ_{a ∈ i} ∂_a P · g_a` -/
def dListApply (P : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (i : Fin 3) (g : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) :
    Kbar m₁ m₂ m₃ :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), polyBar (pderiv (some a) P) * g a

/-- `M = ∏_{ℓ∈Δ} ∂_u ∂_v log S_ℓ` -/
def mixedM {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    (AF : ∀ s : Δ, ActiveForm ED Δ Dx s) (u w : Idx m₁ m₂ m₃) : Kbar m₁ m₂ m₃ :=
  ∏ s : Δ, (let S := Sval (Kbar m₁ m₂ m₃) T (AF s).ρ (AF s).nv
            Dx u (Dx w S / S))

/-- `D(z, h)` for `h` over `ℂ(z,x)` -/
def evalAtVec (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) : Kzx m₁ m₂ m₃ :=
  aeval (fun o => Option.elim o (genPt (none : ZX m₁ m₂ m₃)) h) D

/-- value group `ℝᵐ⁰` (real weights) -/
abbrev Γr := WithZero (Multiplicative ℝ)

/-- `exp(−q)` in `ℝᵐ⁰` -/
def expNegR (q : ℝ) : Γr := ((Multiplicative.ofAdd (-q) : Multiplicative ℝ) : Γr)

/-- `v` extends the monomial valuation of `ℂ[z,x]` with weight `cz` on `z` and `wx a` on `x_a`
(`ord f = min` over the support of `cz·k + Σ wx_a β_a`; this is "`x = z^{w} X` with `X` independent") -/
def IsMonomialExt (cz : ℝ) (wx : Idx m₁ m₂ m₃ → ℝ) (v : Valuation (Kbar m₁ m₂ m₃) Γr) : Prop :=
  ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∀ h : f.support.Nonempty,
    v (polyBar f) = expNegR (f.support.inf' h fun c =>
      cz * (c none : ℝ) + ∑ a, wx a * (c (some a) : ℝ))

end Circle
