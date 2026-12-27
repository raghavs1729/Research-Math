import P.S45.PoleFinal
import P.S45.TangentAssembly

/-!
# QD/MixedCore — B4.11 (`M = 0`) with the norm count needed only for tangent denominators

Section 4's `S45.mixed_zero_of_poles` (`P/S45/MixedAssembly.lean`) takes the norm count `hnorm` for EVERY nonzero
`L` dividing `N(Y)²` for all fields `Y`. The source (`w2-a7.tex` `prop:w2-mixed`, step "Width"; at the quarter
`w3-norm.tex` `prop:w3-mixed`) applies the norm count only to the denominator `Λ` of `M`, whose prime factors are
tangent polynomials involving `x` (`lem:w2-tangdiv` (b)); only then are `Λ` primitive and `Λ(1, ·) ≢ 0` on `E`
(`lem:w2-tangdiv` (c)), the hypotheses of the norm count (`lem:w2-norm`, `lem:w3-norm`).

`mixed_zero_tangent` is `mixed_zero_of_poles` with `hnorm` weakened accordingly: it is required only for `L`
whose irreducible factors involve `x` and are `Tangent` (section 4's `S45.Tangent`, B4.7). The tangency of every
prime factor of the reduced denominator is the second conclusion of section 4's `poleOrder_puiseux`, at every
extension of the `p`-adic order (the pole of `M` is seen by all of them: `M` is rational). One field `Y` with
the hypotheses is needed for that (`hex`). The proof is section 4's, with these additions.
-/

open MvPolynomial
open Circle.S45.Hahn

noncomputable section

namespace Circle.QD

open S45 S45.HT

attribute [-instance] HahnSeries.powerSeriesAlgebra

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- a prime factor `p` of the reduced denominator `B₀` of `M = A₀/B₀` is a pole of `M` for every extension of
the `p`-adic order -/
theorem pole_of_padic {A₀ B₀ p : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {M : 𝕂} (hB0 : B₀ ≠ 0)
    (hrel : IsRelPrime A₀ B₀) (hMdiv : M = polyBar A₀ / polyBar B₀) (hp : Irreducible p) (hpB : p ∣ B₀)
    {v : Valuation 𝕂 Γq} (hv : IsPadicExt p v) : 1 < v M := by
  have hpA : ¬ p ∣ A₀ := fun h => hp.not_isUnit (hrel h hpB)
  have hA0 : A₀ ≠ 0 := fun h => hpA (h ▸ dvd_zero p)
  rw [hMdiv, map_div₀]
  have vA : v (polyBar A₀) = 1 := by
    have := hv A₀ 0 hA0 hpA; rwa [pow_zero, one_mul, Nat.cast_zero, expNeg_zero] at this
  obtain ⟨k, B', hB', hBk⟩ := WfDvdMonoid.max_power_factor hB0 hp
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; rw [h0, pow_zero, one_mul] at hBk; rw [hBk] at hpB; exact hB' hpB
    · exact h0
  have hB'0 : B' ≠ 0 := by rintro rfl; rw [mul_zero] at hBk; exact hB0 hBk
  rw [vA, hBk, hv B' k hB'0 hB']
  have hlt : expNeg (k : ℚ) < 1 := by
    rw [← expNeg_zero, lt_iff_le_and_ne, expNeg_le_iff]
    refine ⟨by exact_mod_cast hk.le, fun h => ?_⟩
    have := (expNeg_le_iff _ _).1 h.ge
    have : (k : ℚ) ≤ 0 := this
    exact absurd hk (by exact_mod_cast not_lt.2 this)
  rw [one_div]
  exact one_lt_inv_iff₀.2 ⟨WithZero.zero_lt_coe _, hlt⟩

/-- **B4.11 (`M = 0`)**, section 4's `mixed_zero_of_poles` with the norm count required only for `L` whose prime
factors involve `x` and are tangent -/
theorem mixed_zero_tangent (hDx : PdExt Dx) (hst : GStable ED Δ) (AF : ∀ s : Δ, ActiveForm ED Δ Dx s)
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
    (PosF : (Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) → Prop) (hex : ∃ Y, PosF Y)
    (hYG : ∀ Y, PosF Y → (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Gsp ED Δ)
    (hYH : ∀ Y, PosF Y → (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ kerF 𝕂 T)
    (hMN : ∀ Y, PosF Y → ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = mixedMΔ AF u w' *
      (∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ^ 2)
    (hreg : ∀ Y, PosF Y → ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D → ∀ s : Δ,
      ∀ v' : Valuation 𝕂 Γq, IsPadicExt D v' →
      v' (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ≤ 1)
    (hnil : ∀ Y, PosF Y → ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D →
      ∀ v' : Valuation 𝕂 Γq, IsPadicExt D v' →
      ∀ c : Idx m₁ m₂ m₃ → 𝕂, (∀ a, v' (c a) ≤ 1) →
      (∀ g ∈ Gsp ED Δ, (∀ a, v' (g a) ≤ 1) → v' (∑ a, c a * g a) < 1) →
      ∃ N : ℕ, ∀ b, v' (((Matrix.of fun b a =>
          Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec c b) < 1)
    (hnorm : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, L ≠ 0 →
      (∀ p, Irreducible p → p ∣ L → (∃ a, some a ∈ p.vars) ∧ Tangent ED Δ p) →
      (∀ Y, PosF Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
        L ∣ P ^ 2) → width T 1 L < 1)
    (hone : ∀ A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ, B ≠ 0 →
      polyBar B * mixedMΔ AF u w' = polyBar A → atOne A = 0) :
    mixedMΔ AF u w' = 0 := by
  classical
  obtain ⟨c, hc⟩ := hMrat
  obtain ⟨A₀, ⟨B₀, hB₀m⟩, hrel, hmk⟩ :=
    IsFractionRing.exists_reduced_fraction (MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
  have hB0 : B₀ ≠ 0 := nonZeroDivisors.ne_zero hB₀m
  have hcab : c = algebraMap _ (Kzx m₁ m₂ m₃) A₀ / algebraMap _ (Kzx m₁ m₂ m₃) B₀ := by
    rw [← hmk, IsFractionRing.mk'_eq_div]
  have hMab : polyBar B₀ * mixedMΔ AF u w' = polyBar A₀ := by
    rw [← hc, hcab, map_div₀]
    simp only [polyBar]
    rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ (polyBar_ne_zero' hB0)
  have hMdiv : mixedMΔ AF u w' = polyBar A₀ / polyBar B₀ := by
    rw [eq_div_iff (polyBar_ne_zero' hB0), mul_comm]; exact hMab
  set S : Δ → 𝕂 := fun s => Sval 𝕂 T (AF s).ρ (AF s).nv
  have hMprod : mixedMΔ AF u w' = ∏ s ∈ (Finset.univ : Finset Δ), Dx u (Dx w' (S s) / S s) := rfl
  -- every prime factor of `B₀` involves `x`
  have hxB : ∀ p, Irreducible p → p ∣ B₀ → ∃ a, some a ∈ p.vars := by
    intro p hp hpB
    by_contra hx
    push_neg at hx
    obtain ⟨z₀, hz⟩ := prime_no_x_assoc hp hx
    have hszB : sz z₀ ∣ B₀ := hz.dvd.trans hpB
    have hszA : ¬ sz z₀ ∣ A₀ := fun h => sz_not_unit z₀ (hrel h hszB)
    exact no_vertical_pole hDx z₀ (Finset.univ : Finset Δ) S (fun s _ => hS s) u w' hB0
      (by rw [← hMprod]; exact hMab) hszA hszB
  -- `B₀ ∣ N(Y)²`
  have hdvd : ∀ Y, PosF Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
      B₀ ∣ P ^ 2 := by
    intro Y hY P hP
    by_cases hP0 : P ^ 2 = 0
    · rw [hP0]; exact dvd_zero _
    refine dvd_of_pole_bounds hB0 hrel hP0 fun p hp hpB => ?_
    obtain ⟨a, ha⟩ := hxB p hp hpB
    obtain ⟨ξ, hDξ, hDa, hξ⟩ := exists_simple_point hp ha
    obtain ⟨ι, -, hιp, -⟩ := HT.exists_iota_D hDx hp a ξ hDξ hDa hξ
    have hv := HT.isPadicExt_w hp a ξ hDξ hDa hξ ι hιp
    set v := (wH 𝕂).comap ι
    refine ⟨v, hv, ?_⟩
    have hpole : 1 < v (mixedMΔ AF u w') := pole_of_padic hB0 hrel hMdiv hp hpB hv
    have h := (poleOrder_puiseux hDx hst AF hcan hS hi hii hiii u w' huw ⟨c, hc⟩ hp ⟨a, ha⟩ hv hpole
      Y (hYG Y hY) (hYH Y hY) (hMN Y hY) (fun s v' hv' => hreg Y hY p hp s v' hv')
      (hnil Y hY p hp)).1
    rw [show polyBar (P ^ 2) = polyBar P ^ 2 by simp [polyBar]]
    rwa [hMdiv, ← hP] at h
  -- every prime factor of `B₀` is tangent
  have htan : ∀ p, Irreducible p → p ∣ B₀ → (∃ a, some a ∈ p.vars) ∧ Tangent ED Δ p := by
    intro p hp hpB
    refine ⟨hxB p hp hpB, fun v hv => ?_⟩
    obtain ⟨Y, hY⟩ := hex
    exact (poleOrder_puiseux hDx hst AF hcan hS hi hii hiii u w' huw ⟨c, hc⟩ hp (hxB p hp hpB) hv
      (pole_of_padic hB0 hrel hMdiv hp hpB hv) Y (hYG Y hY) (hYH Y hY) (hMN Y hY)
      (fun s v' hv' => hreg Y hY p hp s v' hv') (hnil Y hY p hp)).2
  have hw := hnorm B₀ hB0 htan hdvd
  rw [hMprod]
  exact mixed_zero_full T (Finset.univ : Finset Δ) S (fun s _ => hS s) hDx u w' hB0
    (by rw [← hMprod]; exact hMab) hw (hone A₀ B₀ hB0 hMab)

end Circle.QD
