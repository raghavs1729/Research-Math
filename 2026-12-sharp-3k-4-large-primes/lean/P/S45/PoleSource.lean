import P.S45.MixedAssembly
import P.S45.RegInt
import P.S45.NilRed

/-!
# S45/PoleSource — B4.9 and B4.11 with the source's inputs

`poleOrder_puiseux` and `mixed_zero_of_poles` restated with the inputs in the source's form:
* `ℓ_s(Y)` integral over `ℂ[z,x]` (eigenvalues of `J_Y`; gives `hreg` by `le_one_of_integral`);
* `J_Y^N D ⊆ G` (B3.15; gives `hnil` by `hnil_of`);
* (`N(Y)` is then a polynomial, `poly_of_integral_rat`, so the premise of `hnorm` is not vacuous.)
The Galois-side inputs (`GStable`, `Canonical`, rationality of `M`, `M·N²`, `Y ∈ G`) are discharged on the
other side of the `Matrix.gram` clash by `gstable_of_positive`, `canonical_of` + `hcan_of_unique`,
`mixed_rat_of`, `kerF_le_Gsp`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- integrality over `ℂ[z,x]` -/
def IntegralPoly (y : 𝕂) : Prop :=
  ∃ p : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ), p.Monic ∧ p.eval₂ polyBarHom y = 0

/-- **B4.9 with the source's inputs**, for every extension `v` of the `D`-adic order -/
theorem poleOrder_source (hDx : PdExt Dx) (hst : GStable ED Δ) (AF : ∀ s : Δ, ActiveForm ED Δ Dx s)
    (hcan : Canonical AF)
    (hS : ∀ s : Δ, Sval 𝕂 T (AF s).ρ (AF s).nv ≠ 0)
    (hi : ∀ s : Δ, ∀ i a, listOf a = i →
      alphaLog 𝕂 T (AF s).nv i a * Sval 𝕂 T (AF s).ρ (AF s).nv = Dx a (Sval 𝕂 T (AF s).ρ (AF s).nv))
    (hii : ∀ s : Δ, ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T (AF s).nv i a) * g a +
        (∑ a, alphaLog 𝕂 T (AF s).nv i a * w a) * (∑ a, alphaLog 𝕂 T (AF s).nv i a * g a) = 0)
    (hiii : ∀ s : Δ, ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T (AF s).nv i a * g a = ED.lam s g)
    (u w' : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w')
    (hMrat : ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = mixedMΔ AF u w')
    {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D) (hDx' : ∃ a, some a ∈ D.vars)
    {v : Valuation 𝕂 Γq} (hv : IsPadicExt D v) (hpole : 1 < v (mixedMΔ AF u w'))
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hYG : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Gsp ED Δ)
    (hYH : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ kerF 𝕂 T)
    (hMN : ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = mixedMΔ AF u w' *
      (∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ^ 2)
    (hint : ∀ s : Δ, IntegralPoly (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))))
    (hJN : ∃ N : ℕ, ∀ d : Idx m₁ m₂ m₃ → 𝕂, ((Matrix.of fun a b =>
      Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec d ∈ Gsp ED Δ) :
    v (mixedMΔ AF u w' *
        (∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ^ 2) ≤ 1 ∧
    (∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1) :=
  poleOrder_puiseux hDx hst AF hcan hS hi hii hiii u w' huw hMrat hD hDx' hv hpole Y hYG hYH hMN
    (fun s v' hv' => le_one_of_integral hD hv' (hint s)) (hnil_of hst hDx hD Y hJN)

/-- **B4.11 with the source's inputs** -/
theorem mixed_zero_source (hDx : PdExt Dx) (hst : GStable ED Δ) (AF : ∀ s : Δ, ActiveForm ED Δ Dx s)
    (hcan : Canonical AF)
    (hS : ∀ s : Δ, Sval 𝕂 T (AF s).ρ (AF s).nv ≠ 0)
    (hi : ∀ s : Δ, ∀ i a, listOf a = i →
      alphaLog 𝕂 T (AF s).nv i a * Sval 𝕂 T (AF s).ρ (AF s).nv = Dx a (Sval 𝕂 T (AF s).ρ (AF s).nv))
    (hii : ∀ s : Δ, ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T (AF s).nv i a) * g a +
        (∑ a, alphaLog 𝕂 T (AF s).nv i a * w a) * (∑ a, alphaLog 𝕂 T (AF s).nv i a * g a) = 0)
    (hiii : ∀ s : Δ, ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T (AF s).nv i a * g a = ED.lam s g)
    (u w' : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w')
    (hMrat : ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = mixedMΔ AF u w')
    (PosF : (Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) → Prop)
    (hYG : ∀ Y, PosF Y → (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Gsp ED Δ)
    (hYH : ∀ Y, PosF Y → (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ kerF 𝕂 T)
    (hMN : ∀ Y, PosF Y → ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = mixedMΔ AF u w' *
      (∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ^ 2)
    (hint : ∀ Y, PosF Y → ∀ s : Δ,
      IntegralPoly (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))))
    (hJN : ∀ Y, PosF Y → ∃ N : ℕ, ∀ d : Idx m₁ m₂ m₃ → 𝕂, ((Matrix.of fun a b =>
      Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec d ∈ Gsp ED Δ)
    (hnorm : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, L ≠ 0 →
      (∀ Y, PosF Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
        L ∣ P ^ 2) → width T 1 L < 1)
    (hone : ∀ A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ, B ≠ 0 →
      polyBar B * mixedMΔ AF u w' = polyBar A → atOne A = 0) :
    mixedMΔ AF u w' = 0 :=
  mixed_zero_of_poles hDx hst AF hcan hS hi hii hiii u w' huw hMrat PosF hYG hYH hMN
    (fun Y hY D hD s v' hv' => le_one_of_integral hD hv' (hint Y hY s))
    (fun Y hY D hD => hnil_of hst hDx hD Y (hJN Y hY)) hnorm hone

end S45

end Circle
