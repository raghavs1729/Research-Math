import P.S45.PoleSource
import P.S45.Canon
import P.S45.IntegralLam

/-!
# S45/PoleFinal — B4.9 and B4.11 with all inputs from outside B4.3/B4.4/B4.8 discharged

Possible since the `Matrix.gram` clash is gone (the Pfaffian block renamed its `gram` to `altGram`). From `poleOrder_source`,
`mixed_zero_source` (IntExp side), the Galois-side lemmas (`gstable_of_positive`, `canonical_of`,
`hcan_of_unique`, `mixed_rat_of`, `kerF_le_Gsp`) and this block's `hint_of`, `hJN_of`
(`S45/IntegralLam.lean`):

* **`poleOrder_final`** (B4.9, both conclusions, every extension `v` of the `D`-adic order) for every
  polynomial field `Y` of a positive plane, from: the active forms `AF` with `S_s ≠ 0`, the logarithmic
  equations (i)–(iii) (B4.4) and `ConormalUnique` for `t ∈ Δ` (B4.3).
* **`mixed_zero_final`** (B4.11, `M = 0`) from the same and B4.8 (`hnorm`) and the vanishing at `z = 1`
  (`hone`).
Leaf over `IntExp`: compile with `lake env lean -o`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- a polynomial field of a positive plane -/
def PosField (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ∃ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 ∧ (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

theorem posField_props (hΔ : IsPositiveActive MM S3 ED Δ) {Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hY : PosField MM S3 ED Δ Y) :
    (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen MM.T ∧
    ∀ t ∉ Δ, ED.lam t (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = 0 := by
  obtain ⟨𝒰, h𝒰, hY𝒰⟩ := hY
  obtain ⟨dF, L, q₀, Q, k, η, _, -, -, -, -, h⟩ := h𝒰
  obtain ⟨-, -, -, hle, hact⟩ := h
  exact ⟨hle hY𝒰, fun t ht => lam_eq_zero_of_active ED hact hY𝒰 t ht⟩

theorem positive_d (hΔ : IsPositiveActive MM S3 ED Δ) : ∀ s ∈ Δ, ED.d s = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, hd1, -⟩ := hΔ
  exact hd1

theorem positive_nonempty (hΔ : IsPositiveActive MM S3 ED Δ) : Δ.Nonempty := by
  obtain ⟨-, -, -, -, -, -, -, horb, -, -⟩ := hΔ
  obtain ⟨s, hs⟩ := horb.1
  exact ⟨s, hs⟩

/-- **B4.9 with the inputs of B4.3, B4.4 only** -/
theorem poleOrder_final (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    (AF : ∀ s : Δ, ActiveForm ED Δ Dx s) (hU : ∀ t ∈ Δ, ConormalUnique ED t)
    (hS : ∀ s : Δ, Sval 𝕂 MM.T (AF s).ρ (AF s).nv ≠ 0)
    (hi : ∀ s : Δ, ∀ i a, listOf a = i →
      alphaLog 𝕂 MM.T (AF s).nv i a * Sval 𝕂 MM.T (AF s).ρ (AF s).nv =
        Dx a (Sval 𝕂 MM.T (AF s).ρ (AF s).nv))
    (hii : ∀ s : Δ, ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 MM.T (AF s).nv i a) * g a +
        (∑ a, alphaLog 𝕂 MM.T (AF s).nv i a * w a) * (∑ a, alphaLog 𝕂 MM.T (AF s).nv i a * g a) = 0)
    (hiii : ∀ s : Δ, ∀ i, ∀ g ∈ kerF 𝕂 MM.T, ∑ a, alphaLog 𝕂 MM.T (AF s).nv i a * g a = ED.lam s g)
    (u w' : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w')
    {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D) (hDx' : ∃ a, some a ∈ D.vars)
    {v : Valuation 𝕂 Γq} (hv : IsPadicExt D v) (hpole : 1 < v (mixedMΔ AF u w'))
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hY : PosField MM S3 ED Δ Y) :
    v (mixedMΔ AF u w' *
        (∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ^ 2) ≤ 1 ∧
    (∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1) := by
  have hcl := galClosed_of_positive hΔ
  have hd1 := positive_d hΔ
  have hd : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s hs => by rw [hd1 s hs]; exact one_ne_zero
  have hne := positive_nonempty hΔ
  have hcan := hcan_of_unique hDx hcl hd hU AF
  obtain ⟨hYH, hin⟩ := posField_props hΔ hY
  have hYker := toBar_mem_kerF hYH
  have hrat := mixed_rat_of hDx hcl hd AF hcan u w' hYker
  exact poleOrder_source hDx (gstable_of_positive hΔ) AF (canonical_of hcl hd AF hcan) hS hi hii hiii
    u w' huw hrat.1 hD hDx' hv hpole Y (kerF_le_Gsp hne hYker) hYker hrat.2 (hint_of ED hd1 hYH)
    (hJN_of ED hDx hne hYH hin)

/-- **B4.11 (`M = 0`) with the inputs of B4.3, B4.4, B4.8 and the vanishing at `z = 1` only** -/
theorem mixed_zero_final (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    (AF : ∀ s : Δ, ActiveForm ED Δ Dx s) (hU : ∀ t ∈ Δ, ConormalUnique ED t)
    (hS : ∀ s : Δ, Sval 𝕂 MM.T (AF s).ρ (AF s).nv ≠ 0)
    (hi : ∀ s : Δ, ∀ i a, listOf a = i →
      alphaLog 𝕂 MM.T (AF s).nv i a * Sval 𝕂 MM.T (AF s).ρ (AF s).nv =
        Dx a (Sval 𝕂 MM.T (AF s).ρ (AF s).nv))
    (hii : ∀ s : Δ, ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 MM.T (AF s).nv i a) * g a +
        (∑ a, alphaLog 𝕂 MM.T (AF s).nv i a * w a) * (∑ a, alphaLog 𝕂 MM.T (AF s).nv i a * g a) = 0)
    (hiii : ∀ s : Δ, ∀ i, ∀ g ∈ kerF 𝕂 MM.T, ∑ a, alphaLog 𝕂 MM.T (AF s).nv i a * g a = ED.lam s g)
    (u w' : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w')
    (hnorm : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, L ≠ 0 →
      (∀ Y, PosField MM S3 ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
        L ∣ P ^ 2) → width MM.T 1 L < 1)
    (hone : ∀ A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ, B ≠ 0 →
      polyBar B * mixedMΔ AF u w' = polyBar A → atOne A = 0) :
    mixedMΔ AF u w' = 0 := by
  have hcl := galClosed_of_positive hΔ
  have hd1 := positive_d hΔ
  have hd : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s hs => by rw [hd1 s hs]; exact one_ne_zero
  have hne := positive_nonempty hΔ
  have hcan := hcan_of_unique hDx hcl hd hU AF
  have hrat0 := mixed_rat_of hDx hcl hd AF hcan u w' (xF_mem_kerF (T := MM.T))
  exact mixed_zero_source hDx (gstable_of_positive hΔ) AF (canonical_of hcl hd AF hcan) hS hi hii hiii
    u w' huw hrat0.1 (PosField MM S3 ED Δ)
    (fun Y hY => kerF_le_Gsp hne (toBar_mem_kerF (posField_props hΔ hY).1))
    (fun Y hY => toBar_mem_kerF (posField_props hΔ hY).1)
    (fun Y hY => (mixed_rat_of hDx hcl hd AF hcan u w' (toBar_mem_kerF (posField_props hΔ hY).1)).2)
    (fun Y hY => hint_of ED hd1 (posField_props hΔ hY).1)
    (fun Y hY => hJN_of ED hDx hne (posField_props hΔ hY).1 (posField_props hΔ hY).2) hnorm hone

end S45

end Circle
