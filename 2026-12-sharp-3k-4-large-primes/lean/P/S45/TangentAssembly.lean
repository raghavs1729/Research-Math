import P.S45.TangentB
import P.S45.TangentDiv

/-!
# S45/TangentAssembly — `tangentDivisor` (B4.7) from the proved parts and named inputs

Proved (this block): the product formula on `H` (`tangent_b_product`, (b) without "`n_s = 0` on `Δ`"),
homogeneity, (c) from (b) (`tangent_c_of_b`). Named inputs (analytic; source w2-a7.tex
`lem:w2-tangdiv`):

* `TangentGraphInput` — (a): a tangent `D` does not vanish identically on the focal graph.
  Source proof: the chart `x = y + Σ c_j h_j` (graph variables and `c` holomorphic coordinates,
  B3.1/B3.16, other block) along which `∂_{c_j} D / D` is holomorphic off codimension two, hence
  everywhere (Hartogs' extension theorem: not in mathlib; Krantz, *Function theory of several complex
  variables*, Thm 1.2.6), then uniqueness for `∂_c D = (holomorphic) · D` along coordinate lines.
* `ActiveGraphInput` — the source's "if `Δ` occurred then `Π(z,y) = 0` at generic graph points, as
  `ℓ(y) = 0` (`y ∈ H_0 = ker ℓ`)": an evaluation of the algebraic functions `λ_s` (`s ∈ Δ`) at graph
  points (B3.16, other block).
* `TangentEInput` — (d) (source (c)): uses the polar lemma (B3.14, `polarPair`, other block)
  at `z = 1` together with (c); not attempted here.

`tangentDivisor_of`: `tangentDivisor`, word for word, from these inputs and the existence of
one extension of the `D`-adic order (`hv0`; proved as `exists_padicExt_D`; the version without `hv0` is
`tangentDivisor_planner` in `S45/TangentBFull.lean`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- tangency hypothesis of `tangentDivisor` -/
def Tangent {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n))
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ∀ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt D v →
    ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1

/-- **named input**: B4.7 (a) -/
def TangentGraphInput (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D → LaurentPrimitive D → (∃ a, some a ∈ D.vars) →
    Tangent ED Δ D → ∃ pt ∈ S3.G.graphPoints MM.T, evalZX pt D ≠ 0

/-- **named input**: a polynomial whose restriction to `H` contains an active eigenform vanishes on
the focal graph -/
def ActiveGraphInput (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∀ (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (n : Fin ED.n → ℕ),
    (∀ h ∈ Hgen MM.T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) =
      polyBar D * ∏ s, ED.lam s (toBar h) ^ n s) →
    (∃ s ∈ Δ, n s ≠ 0) → ∀ pt ∈ S3.G.graphPoints MM.T, evalZX pt D = 0

/-- **named input**: B4.7 (d) -/
def TangentEInput (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D → LaurentPrimitive D → (∃ a, some a ∈ D.vars) →
    Tangent ED Δ D → aeval genE (atOne D) ≠ 0

/-- **B4.7, `tangentDivisor`**, from the named inputs -/
theorem tangentDivisor_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ)
    (hE : TangentEInput MM S3 ED Δ)
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hD : Irreducible D) (hDp : LaurentPrimitive D)
    (hDx : ∃ a, some a ∈ D.vars)
    (htan : ∀ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt D v →
      ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1)
    (hv0 : ∃ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt D v) :
    (∃ pt ∈ S3.G.graphPoints MM.T, evalZX pt D ≠ 0) ∧
    (∃ n : Fin ED.n → ℕ, (∀ s ∈ Δ, n s = 0) ∧ ∀ h ∈ Hgen MM.T,
      algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) =
        polyBar D * ∏ s, ED.lam s (toBar h) ^ n s) ∧
    (∀ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 → ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 → ∀ c : ℂ,
      aeval (fun o => Option.elim o (X none) (fun a => X (some a) + C c * Y a)) D = D) ∧
    aeval genE (atOne D) ≠ 0 := by
  have ha := hA D hD hDp hDx htan
  obtain ⟨-, n, hn⟩ := tangent_b_product MM S3 ED Δ hΔ D hD htan hv0
  have hnΔ : ∀ s ∈ Δ, n s = 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨pt, hpt, hne⟩ := ha
    exact hne (hL D n hn hc pt hpt)
  exact ⟨ha, ⟨n, hnΔ, hn⟩, tangent_c_of_b D n hnΔ hn, hE D hD hDp hDx htan⟩

end S45

end Circle
