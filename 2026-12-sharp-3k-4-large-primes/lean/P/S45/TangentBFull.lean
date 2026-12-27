import P.S45.PadicExist
import P.S45.TangentAssembly

/-!
# S45/TangentBFull — B4.7 from hypotheses only (no existence hypothesis)

Possible since the `Matrix.gram` clash (the cover argument finding 3) is gone: the Pfaffian block renamed its `gram` to
`altGram` (copied here).
* `tangent_b_planner`: the hypotheses of `tangentDivisor` give `HomogX D` and
  `D(z,h) = D(z,x) ∏_s λ_s(h)^{n_s}` on `H`.
* `tangentDivisor_planner`: `tangentDivisor`, word for word, from the three named analytic
  inputs of `S45/TangentAssembly.lean` only.
Leaf over `IntExp`: compile with `lake env lean -o`.
-/

open MvPolynomial

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

theorem tangent_b_planner (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hD : Irreducible D) (hDx : ∃ a, some a ∈ D.vars)
    (htan : ∀ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt D v →
      ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1) :
    HomogX D ∧ ∃ n : Fin ED.n → ℕ, ∀ h ∈ Hgen MM.T,
      algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) = polyBar D * ∏ s, ED.lam s (toBar h) ^ n s :=
  tangent_b_product MM S3 ED Δ hΔ D hD htan (exists_padicExt_D hD hDx)

/-- **B4.7, `tangentDivisor`, word for word**, from the named analytic inputs only -/
theorem tangentDivisor_planner (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ)
    (hE : TangentEInput MM S3 ED Δ)
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hD : Irreducible D) (hDp : LaurentPrimitive D)
    (hDx : ∃ a, some a ∈ D.vars)
    (htan : ∀ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt D v →
      ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1) :
    (∃ pt ∈ S3.G.graphPoints MM.T, evalZX pt D ≠ 0) ∧
    (∃ n : Fin ED.n → ℕ, (∀ s ∈ Δ, n s = 0) ∧ ∀ h ∈ Hgen MM.T,
      algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) =
        polyBar D * ∏ s, ED.lam s (toBar h) ^ n s) ∧
    (∀ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 → ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 → ∀ c : ℂ,
      aeval (fun o => Option.elim o (X none) (fun a => X (some a) + C c * Y a)) D = D) ∧
    aeval genE (atOne D) ≠ 0 :=
  tangentDivisor_of MM S3 ED Δ hΔ hA hL hE D hD hDp hDx htan (exists_padicExt_D hD hDx)

end S45

end Circle
