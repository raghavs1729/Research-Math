import P.S45.DistNormBridge
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# S45/NormGridDefs — the substitution of `lem:w2-norm` and the named inputs of `NormGrid`

Source: `lem:w2-norm` (w2-a7.tex l.562–587): substitute `z = T^Q`, `x = G(T)ᵀ p`
along a global section of the positive bundle, count zeros and poles of the substituted norm `N̂(T)`.

**Objects (definitions here).**
* `Gc a' a ∈ ℂ(T)` — the entry `G(T)_{a' a} = Σ_{u ∈ digits a} ζ^{j(a') u} T^u / D'_l(ζ^u)` (same list), the
  `Gmat` over `ℂ(T)`; `xT p a = Σ_{a'} G_{a' a} p_{a'}` the input family;
* `subst p : ℂ[z,x] → ℂ(T)`, `z ↦ T^Q`, `x ↦ x(T,p)`; `substG` the same with `p` indeterminate;
* `normHat Np φ p = Np(T^Q, x(T,p), φ(T))` for the polynomial norm form `Np` (`normPoly_poly`) of a spanning
  family and combination coefficients `φ ∈ ℂ(T)^r`; `normHatG` with `p` indeterminate;
* `toKT : ℂ(T) → K_T` (`T ↦ varT`), to state the combination relation in `K_T`;
* `RegAt f t` — `f ∈ ℂ(T)` is regular at `t ∈ ℂ`; `Tpts` the points `T_s = ζ^s`, `s ∈ 𝒮 = {1,…,⌊aQ⌋−L}`;
  `bandPts` the band points.

**Named inputs** (not proved here; exact sources). Both are stated for eigen-data
with all `d ≥ 1` and at orders with `QInt` (the corrected frame of the orbit argument: padding with a `d = 0` form
makes statements over arbitrary eigen-data false). Both are asked for every band
length `L` (no bound `L ≥ 2m₃+1`), because `IsPositiveActive`, the hypothesis of the consumer `NormGridHyp`, does
not record such a bound for its plane:
* `PlaneSection` — at a gap twist `k ≥ ηQ`: a polynomial spanning family `Y` of `posPlane k`, a section
  `c ∈ GammaSet k` and `φ ∈ ℂ(T)^r` with `fieldX c = Σ_j φ_j(T) Y_j(T^Q, x)` (descent with `ℂ(T)`-coefficients,
  `lem:w2-posfields` "Descent") and `N̂ ≠ 0` as a polynomial in `p` (`prop:w2-orbit`: no member of `Δ` vanishes
  on `𝒰`, `G` generically invertible);
* `NormLine` — for a global section `c ∈ GammaSet 0` vanishing at the band points whose field is a
  `ℂ(T)`-combination of the `Y_j`: for generic `p`, `N̂` is regular at every `t ∉ {T_s} ∪ {1}` (also `t = 0`), has
  at most simple poles at the `T_s`, a pole of order `≤ |Δ|` at `1`, and is regular at `∞` (`lem:w2-norm`, second sentence of the proof; integrality
  as in `prop:w2-orbit`, second paragraph; at the `T_s`: `lem:w2-polar`(b) for every regular section with
  `g ≠ 0` and `prop:w2-orbit`, first paragraph (one polar eigenform, `d = 1`), transported to the `T`-line by
  `lem:w2-inputs`(b)).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace NG

variable {m₁ m₂ m₃ : ℕ}

/-- `ℂ(T)` -/
abbrev RF := RatFunc ℂ

section Grid

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)

/-- `G(T)_{a' a}` over `ℂ(T)` -/
def Gc (a' a : Idx m₁ m₂ m₃) : RF :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q cl a,
      RatFunc.C (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q cl (listOf a) u) * RatFunc.X ^ u
  else 0

/-- the input family `x_a(T, p) = Σ_{a'} G(T)_{a' a} p_{a'}` -/
def xT (p : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) : RF :=
  ∑ a', Gc T Q cl a' a * RatFunc.C (p a')

/-- the substitution `z = T^Q`, `x = G(T)ᵀ p` -/
def subst (p : Idx m₁ m₂ m₃ → ℂ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] RF :=
  aeval fun o => Option.elim o (RatFunc.X ^ Q) (xT T Q cl p)

/-- the substitution with `p` indeterminate -/
def substG : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃) RF :=
  aeval fun o => Option.elim o (MvPolynomial.C (RatFunc.X ^ Q))
    (fun a => ∑ a', MvPolynomial.C (Gc T Q cl a' a) * MvPolynomial.X a')

/-- the substituted norm `N̂(T) = Np(T^Q, x(T,p), φ(T))` -/
def normHat {r : ℕ} (Np : MvPolynomial (Fin r) (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (φ : Fin r → RF)
    (p : Idx m₁ m₂ m₃ → ℂ) : RF :=
  MvPolynomial.eval₂ (subst T Q cl p).toRingHom φ Np

/-- the substituted norm with `p` indeterminate -/
def normHatG {r : ℕ} (Np : MvPolynomial (Fin r) (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (φ : Fin r → RF) :
    MvPolynomial (Idx m₁ m₂ m₃) RF :=
  MvPolynomial.eval₂ (substG T Q cl).toRingHom (fun j => MvPolynomial.C (φ j)) Np

/-- the points `T_s = ζ^s`, `s ∈ 𝒮 = {1, …, ⌊aQ⌋ − L}` -/
def Tpts (L : ℕ) : Finset ℂ :=
  (Finset.Icc 1 (⌊T.A.mass * Q⌋₊ - L)).image fun s : ℕ => zeta Q ^ s

/-- the band points `ζ^n`, `⌊aQ⌋ − L < n ≤ ⌊aQ⌋` -/
def bandPts (L : ℕ) : Finset ℂ :=
  (Finset.Ioc (⌊T.A.mass * Q⌋₊ - L) ⌊T.A.mass * Q⌋₊).image fun n : ℕ => zeta Q ^ n

/-- the output `Y_a(t, p) = Σ_u c_{a,u}(p) t^u` of a section at a point `t` -/
def outAt (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (t : ℂ) (a : Idx m₁ m₂ m₃) :
    MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ∑ u ∈ T.digitsOfArc Q cl a, c a u * MvPolynomial.C (t ^ u)

end Grid

/-- `varT` is transcendental over `ℂ` -/
theorem aeval_varT_ne_zero {f : Polynomial ℂ} (hf : f ≠ 0) :
    Polynomial.aeval (Trio.varT : Trio.KT m₁ m₂ m₃) f ≠ 0 := by
  have ht : Transcendental ℂ (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :=
    (MvPolynomial.algebraicIndependent_X (R := ℂ) (σ := ZX m₁ m₂ m₃)).transcendental none
  have ht' : Transcendental ℂ (Trio.varT : Trio.KT m₁ m₂ m₃) :=
    (transcendental_algebraMap_iff
      (IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Trio.KT m₁ m₂ m₃))).2 ht
  exact fun h => hf (transcendental_iff.1 ht' f h)

/-- `ℂ(T) → K_T`, `T ↦ varT` -/
def toKT : RF →ₐ[ℂ] Trio.KT m₁ m₂ m₃ :=
  RatFunc.liftAlgHom (Polynomial.aeval Trio.varT) fun f hf =>
    mem_nonZeroDivisors_of_ne_zero (aeval_varT_ne_zero (nonZeroDivisors.ne_zero hf))

/-- `f` is regular at `t` -/
def RegAt (f : RF) (t : ℂ) : Prop :=
  ∃ a b : Polynomial ℂ, b.eval t ≠ 0 ∧ f * algebraMap (Polynomial ℂ) RF b = algebraMap (Polynomial ℂ) RF a

/-! ### The gap data and the two named inputs -/

/-- all endpoints lie in `Q⁻¹ℤ` (`S3.IK.QInt`, verbatim) -/
def QInt (T : Trio m₁ m₂ m₃) (Q : ℕ) : Prop :=
  ∀ a : Idx m₁ m₂ m₃, (∃ z : ℤ, (Q : ℝ) * T.startOf a = z) ∧ ∃ z : ℤ, (Q : ℝ) * T.endOf a = z

/-- the data of `IsPositiveActive` at one order `Q` and gap twist `k`, with `QInt` -/
structure GapAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (dF L q₀ : ℕ) (η : ℝ) (Q k : ℕ) [NeZero Q] : Prop where
  adm : Admissible q₀ Q
  qint : QInt MM.T Q
  hk : η * Q ≤ k
  gap : MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
    MM.T.GammaSpan S3.Rsp Q ![true, true, false] L dF k
  ne : MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k ≠ ⊥
  le : MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k ≤ Hgen MM.T
  act : ED.active (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k) = ↑Δ

/-- the combination relation `fieldX c = Σ_j φ_j(T) Y_j(T^Q, x)` -/
def CombRel (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] {r : ℕ}
    (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (φ : Fin r → RF) : Prop :=
  ∀ a, T.fieldX Q ![true, true, false] c a =
    ∑ j, toKT (φ j) * algebraMap _ (Trio.KT m₁ m₂ m₃) (substTQ Q (Y j a))

/-- **input `PlaneSection`** (descent with `ℂ(T)`-coefficients and nonvanishing of `N̂`): at every gap twist of
every large admissible order there are a polynomial spanning family `Y` of `posPlane k`, a section `c ∈ GammaSet k`
and `φ ∈ ℂ(T)^r` with `fieldX c = Σ φ_j Y_j(T^Q, ·)` and `N̂(φ) ≠ 0` as a polynomial in `p` -/
def PlaneSection (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  (∀ s, 1 ≤ ED.d s) → ED.IsOrbit ↑Δ → ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
    ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → ∀ k, GapAt MM S3 ED Δ dF L q₀ η Q k →
      ∃ (r : ℕ) (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
        SpansWith (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k) Y ∧
        ∃ c ∈ MM.T.GammaSet S3.Rsp Q ![true, true, false] L dF k, ∃ φ : Fin r → RF,
          CombRel MM.T Q Y c φ ∧
          ∀ Np : MvPolynomial (Fin r) (MvPolynomial (ZX m₁ m₂ m₃) ℂ),
            MvPolynomial.map polyBarHom Np = normPoly ED Δ Y →
            normHatG MM.T Q ![true, true, false] Np φ ≠ 0

/-- **input `NormLine`** (poles of the substituted norm, in the shape of the degree steps
`Step3At`/`Step4OAt`/`Step4BAt`/`OrdBound` for the orbit `Δ`, `j = |Δ|`, plus the polar step at `𝒮`): for every
section `c ∈ Γ(k)` at a gap twist whose field is a `ℂ(T)`-combination of a spanning family, and generic `p`,
`f = N̂` is regular at every `t ≠ 0` off `{T_s} ∪ band ∪ {1}`, has at most simple poles at the `T_s`, poles of order
`≤ |Δ|` at the band points and at `1`, is regular at `0`, and, when `f ≠ 0`, has order `≥ |Δ| k − C` at `∞`
(`C` independent of `Q`, `k`). Asked for an orbit `Δ` of forms with `d = 1` (as recorded by `IsPositiveActiveL`). Source: w2-a7.tex l.572–575, w2-a6.tex l.939–955 (integrality, band: "pole order at most `j`"), l.854–902
and l.921–927 (polar). The point `T = 1`: with `G` (`ζ^{j(a')u}`, not the paper's `q^{(j−1)u}`,
w2-a6.tex l.666–670) `det G_l(1) = 0` and `x(1,p) ∈ E`, a polar point whose value condition (`Ω'`) is vacuous; there
each eigenvalue of `A_Y` has valuation `≥ −1`, hence the order `≥ −|Δ|`. -/
def NormLine (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  (∀ s, 1 ≤ ED.d s) → ED.IsOrbit ↑Δ → (∀ s ∈ Δ, ED.d s = 1) → ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → ∃ C : ℕ, ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
    ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → ∀ k, GapAt MM S3 ED Δ dF L q₀ η Q k →
      ∀ (r : ℕ) (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
        SpansWith (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k) Y →
        ∀ Np : MvPolynomial (Fin r) (MvPolynomial (ZX m₁ m₂ m₃) ℂ),
          MvPolynomial.map polyBarHom Np = normPoly ED Δ Y →
        ∀ c ∈ MM.T.GammaSet S3.Rsp Q ![true, true, false] L dF k,
        ∀ φ : Fin r → RF, CombRel MM.T Q Y c φ →
          ∃ h : MvPolynomial (Idx m₁ m₂ m₃) ℂ, h ≠ 0 ∧ ∀ p, MvPolynomial.eval p h ≠ 0 →
            let f := normHat MM.T Q ![true, true, false] Np φ p
            (∀ t : ℂ, t ≠ 0 → t ∉ Tpts MM.T Q L → t ∉ bandPts MM.T Q L → t ≠ 1 → RegAt f t) ∧
            (∀ t ∈ Tpts MM.T Q L, RegAt ((RatFunc.X - RatFunc.C t) * f) t) ∧
            (∀ t ∈ bandPts MM.T Q L, RegAt ((RatFunc.X - RatFunc.C t) ^ Δ.card * f) t) ∧
            RegAt ((RatFunc.X - RatFunc.C 1) ^ Δ.card * f) 1 ∧
            RegAt f 0 ∧ (f ≠ 0 → f.intDegree + (Δ.card * k : ℕ) ≤ C)

/-- `IsPositiveActive` with the band bound `L ≥ 2m₃ + 1` recorded (every frame in the tree uses it) -/
def IsPositiveActiveL (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (dF L q₀ Q₀ : ℕ) (η : ℝ), 2 * m₃ + 1 ≤ L ∧ 0 < η ∧ 0 < q₀ ∧ ED.IsOrbit ↑Δ ∧ (∀ s ∈ Δ, ED.d s = 1) ∧
    ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q → ∃ k : ℕ, η * Q ≤ k ∧
      let cl : Fin 3 → Bool := ![true, true, false]
      let 𝒰 := MM.T.posPlane S3.Rsp Q cl L dF k
      MM.T.GammaSpan S3.Rsp Q cl L dF (k - ⌈η * Q⌉₊) = MM.T.GammaSpan S3.Rsp Q cl L dF k ∧
      𝒰 ≠ ⊥ ∧ 𝒰 ≤ Hgen MM.T ∧ ED.active 𝒰 = ↑Δ ∧
      ∀ Y, PolyKernelField MM.T Y →
        (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 → ∀ l,
        algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃)
            (∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
              MvPolynomial.pderiv (some a) (S3.f l) * Y a)) =
          algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (S3.f l)) *
            ∑ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))

theorem IsPositiveActiveL.isPositiveActive {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    {ED : EigenData MM.T} {Δ : Finset (Fin ED.n)} (h : IsPositiveActiveL MM S3 ED Δ) :
    IsPositiveActive MM S3 ED Δ := by
  obtain ⟨dF, L, q₀, Q₀, η, -, h1, h2, h3, h4, h5⟩ := h
  exact ⟨dF, L, q₀, Q₀, η, h1, h2, h3, h4, h5⟩

end NG

end S45

end Circle
