import P.S45.QPBPolar
import P.S45.PoleAtS

/-!
# S45/QPBMain — `QPerBranchK`

At a datum `W = w ∘ ψb` over a point of `𝒮` at which `λ_s` has a pole (`datum_setup`): a refinement `O' ⊆ O_W` of
`K̄` over the chart's trace on `K` (`exists_refinement`, `OV_le`), conjugate to the chart by some `g` (L7,
`exists_conj_of_comap`); `g⁻¹` carries `λ_s` to the chart's polar form `λ_{i₀}` (`relabel_i₀`); on `𝕃_s`, `O'` and
`O_W` agree (a place of `𝕃_s` is a DVR, `LField_iff_of_le`).
(a): two such data give `g₁⁻¹ = g₂⁻¹` on `𝕃_s ⊆ K(λ_s)` (`agree_adjoin`), hence the same valuation ring on `𝕃_s`.
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **two valuation subrings `O₁ ⊆ O₂` of `K̄`, both proper on `𝕃_s`, agree on `𝕃_s`** -/
theorem LField_iff_of_le {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) {O₁ O₂ : ValuationSubring 𝕂}
    (h12 : O₁ ≤ O₂) (hC : ∀ c : ℂ, algebraMap ℂ 𝕂 c ∈ O₁)
    (hz : (((zL ED s - 1 : LField ED s) : 𝕂))⁻¹ ∉ O₂) (x : LField ED s) :
    (x : 𝕂) ∈ O₁ ↔ (x : 𝕂) ∈ O₂ := by
  let i : LField ED s →+* 𝕂 := (LField ED s).val.toRingHom
  have hi : ∀ y : LField ED s, i y = (y : 𝕂) := fun y => rfl
  let A : ValuationSubring (LField ED s) := O₁.comap i
  let B : ValuationSubring (LField ED s) := O₂.comap i
  have hzA : (zL ED s - 1)⁻¹ ∉ B := by
    show i (zL ED s - 1)⁻¹ ∉ O₂
    rw [map_inv₀]; exact hz
  let P : CirclePlan.Curve.Place (LField ED s) := ⟨A, fun c => by
      show i (algebraMap ℂ (LField ED s) c) ∈ O₁
      rw [show i (algebraMap ℂ (LField ED s) c) = algebraMap ℂ 𝕂 c from (LField ED s).val.commutes c]
      exact hC c,
    fun htop => hzA (h12 (show i (zL ED s - 1)⁻¹ ∈ O₁ from
      (show (zL ED s - 1)⁻¹ ∈ A from htop ▸ ValuationSubring.mem_top _)))⟩
  have := LField_finite ED s
  obtain ⟨v, hv, hvA⟩ := CirclePlan.Curve.exists_normalized (zL_transcendental ED s) P
  have hle : v.valuationSubring ≤ B := by
    rw [hvA]; intro y hy; exact h12 hy
  refine ⟨fun h => h12 h, fun h => ?_⟩
  have h1 := le_one_of_mem_of_surj v hv B hle hzA x h
  have : x ∈ v.valuationSubring := (Valuation.mem_valuationSubring_iff _ _).2 h1
  rw [hvA] at this
  exact this

/-- two `K`-automorphisms agreeing on a set agree on the field it generates -/
theorem agree_adjoin (σ τ : Gal m₁ m₂ m₃) (S : Set 𝕂) (h : ∀ c ∈ S, σ c = τ c) :
    ∀ x ∈ IntermediateField.adjoin (Kzx m₁ m₂ m₃) S, σ x = τ x := by
  let E : IntermediateField (Kzx m₁ m₂ m₃) 𝕂 :=
    { carrier := {x | σ x = τ x}
      mul_mem' := fun {a b} (ha : σ a = τ a) (hb : σ b = τ b) => show σ (a * b) = τ (a * b) by
        rw [map_mul, map_mul, ha, hb]
      add_mem' := fun {a b} (ha : σ a = τ a) (hb : σ b = τ b) => show σ (a + b) = τ (a + b) by
        rw [map_add, map_add, ha, hb]
      algebraMap_mem' := fun r => show σ (algebraMap _ 𝕂 r) = τ (algebraMap _ 𝕂 r) by
        rw [AlgEquiv.commutes, AlgEquiv.commutes]
      inv_mem' := fun a (ha : σ a = τ a) => show σ a⁻¹ = τ a⁻¹ by rw [map_inv₀, map_inv₀, ha] }
  have hle : IntermediateField.adjoin (Kzx m₁ m₂ m₃) S ≤ E := IntermediateField.adjoin_le_iff.2 h
  exact fun x hx => hle hx

/-- the constants are in a valuation subring over the chart's trace -/
theorem const_mem {O : ValuationSubring 𝕂} (hO : O.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) = OV m₁ m₂ m₃)
    (c : ℂ) : algebraMap ℂ 𝕂 c ∈ O := by
  have e : algebraMap ℂ 𝕂 c = algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap ℂ (Kzx m₁ m₂ m₃) c) :=
    IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) 𝕂 c
  rw [e]
  show algebraMap ℂ (Kzx m₁ m₂ m₃) c ∈ O.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂)
  rw [hO, mem_OV, S3.PV.ι_C]
  have : (algebraMap ℂ (Kst m₁ m₂ m₃) c) =
      algebraMap (S3.PV.Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) (MvPolynomial.C c) := by
    rw [IsScalarTower.algebraMap_apply ℂ (S3.PV.Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃)]; rfl
  rw [this]
  exact S3.PV.val_poly _


/-- `W(z − 1) < 1` at a datum -/
theorem zL_inv_not_mem {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (Q : ℕ) [NeZero Q]
    {κ : Trio.KT m₁ m₂ m₃ →+* 𝕂} {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : 𝕂 →+* Ω}
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation Ω Γ} (hD : SDatum T Q κ ι ψb w) :
    (((zL ED s - 1 : LField ED s) : 𝕂))⁻¹ ∉ (w.comap ψb).valuationSubring := by
  obtain ⟨hκ, hc, hw, n, -, hnT⟩ := hD
  have hc₀ := compat_of_compatTC hκ hc
  have hzpi : ψb ((zL ED s - 1 : LField ED s) : 𝕂) = ι (TF ^ Q - 1) := by
    have e1 : ((zL ED s - 1 : LField ED s) : 𝕂) = polyBar (X none) - 1 := rfl
    have e2 := hc₀ (X none)
    rw [substA, eval₂Hom_X'] at e2
    rw [e1, map_sub, map_one, e2, map_sub, map_one]
    rfl
  have hlt : w (ψb ((zL ED s - 1 : LField ED s) : 𝕂)) < 1 := by
    rw [hzpi, val_pi hw hnT]; exact hnT
  have hx0 : ((zL ED s - 1 : LField ED s) : 𝕂) ≠ 0 := by
    intro h0
    have h1 : zL ED s - 1 = 0 := Subtype.ext h0
    apply zL_transcendental ED s
    rw [sub_eq_zero.1 h1]; exact isAlgebraic_one
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  intro h
  have h1 : w (ψb ((zL ED s - 1 : LField ED s) : 𝕂)) * w (ψb ((zL ED s - 1 : LField ED s) : 𝕂)⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
  have h2 : (1 : Γ) ≤ w (ψb ((zL ED s - 1 : LField ED s) : 𝕂)) := by
    calc (1 : Γ) = _ := h1.symm
      _ ≤ w (ψb ((zL ED s - 1 : LField ED s) : 𝕂)) := mul_le_of_le_one_right' h
  exact absurd hlt (not_lt.2 h2)

/-- **the setting at a datum with a pole of `λ_s`** -/
theorem datum_setup (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀) (Δ : Finset (Fin ED.n))
    (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l) (hQ4 : ⌊QM.T.A.mass * Q⌋₊ = Q / 4)
    (hdet : (GA QM.T Q clC).det ≠ 0) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hU : fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q)
    {κ : Trio.KT m₁ m₂ m₃ →+* 𝕂} {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : 𝕂 →+* Ω}
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation Ω Γ} (hD : SDatum QM.T Q κ ι ψb w)
    (s : Fin ED.n) (hpole : 1 < w (ψb (lamT ED s κ (fieldXRange QM.T Q lo hi c)))) :
    ∃ (O : ValuationSubring 𝕂) (g : Gal m₁ m₂ m₃), O.comap (algebraMap (Kzx m₁ m₂ m₃) 𝕂) = OV m₁ m₂ m₃ ∧
      (∀ x, x ∈ O ↔ (g⁻¹ : Gal m₁ m₂ m₃) x ∈ Och m₁ m₂ m₃) ∧
      (∀ h ∈ Hgen QM.T, (g⁻¹ : Gal m₁ m₂ m₃) (ED.lam s (toBar h)) = ED.lam i₀ (toBar h)) ∧
      (∀ x : LField ED s, (x : 𝕂) ∈ O ↔ w (ψb (x : 𝕂)) ≤ 1) ∧
      ∃ Yb ∈ Hgen QM.T, (∀ a, S3.PV.val (S3.PV.φ (S3.PV.ι (Yb a))) ≤ 1) ∧ ED.lam s (toBar Yb) ∉ O := by
  obtain ⟨Yb, hYb, hint, hpl⟩ := exists_polar_vec QM ED Δ Q hD hdet lo hi c hU s hpole
  set OW := (w.comap ψb).valuationSubring
  obtain ⟨O, hOW, hO⟩ := exists_refinement (algebraMap (Kzx m₁ m₂ m₃) 𝕂) OW (OV m₁ m₂ m₃) (OV_le QM Q hG hD hQ4)
  obtain ⟨g, hg⟩ := exists_conj_of_comap (O₁ := Och m₁ m₂ m₃) (O₂ := O) (by rw [Och_comap, hO])
  have hnot : ED.lam s (toBar Yb) ∉ O := fun h => by
    have := hOW h
    rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply] at this
    exact absurd hpl (not_lt.2 this)
  refine ⟨O, g, hO, hg, relabel_i₀ QM SD ED hd i₀ hpol hg hYb hint hnot, fun x => ?_, Yb, hYb, hint, hnot⟩
  rw [LField_iff_of_le ED s hOW (const_mem hO) (zL_inv_not_mem ED s Q hD) x]
  rfl

/-- **(a)**: two data at which `λ_s` has a pole induce the same valuation ring on `𝕃_s` -/
theorem perBranch_a (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hpol : QC2.IsPolarOn ED (Hgen QM.T) i₀) (Δ : Finset (Fin ED.n))
    (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l) (hQ4 : ⌊QM.T.A.mass * Q⌋₊ = Q / 4)
    (hdet : (GA QM.T Q clC).det ≠ 0) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hU : fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q)
    (s : Fin ED.n)
    {κ : Trio.KT m₁ m₂ m₃ →+* 𝕂} {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : 𝕂 →+* Ω}
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation Ω Γ} (hD : SDatum QM.T Q κ ι ψb w)
    (hpole : 1 < w (ψb (lamT ED s κ (fieldXRange QM.T Q lo hi c))))
    {κ' : Trio.KT m₁ m₂ m₃ →+* 𝕂} {Ω' : Type} [Field Ω'] {ι' : FTA m₁ m₂ m₃ →+* Ω'} {ψb' : 𝕂 →+* Ω'}
    {Γ' : Type} [LinearOrderedCommGroupWithZero Γ'] {w' : Valuation Ω' Γ'} (hD' : SDatum QM.T Q κ' ι' ψb' w')
    (hpole' : 1 < w' (ψb' (lamT ED s κ' (fieldXRange QM.T Q lo hi c)))) (x : LField ED s) :
    w (ψb (x : 𝕂)) ≤ 1 ↔ w' (ψb' (x : 𝕂)) ≤ 1 := by
  obtain ⟨O₁, g₁, -, hg₁, hr₁, hL₁, -⟩ :=
    datum_setup QM SD ED hd i₀ hpol Δ Q hG hQ4 hdet lo hi c hU hD s hpole
  obtain ⟨O₂, g₂, -, hg₂, hr₂, hL₂, -⟩ :=
    datum_setup QM SD ED hd i₀ hpol Δ Q hG hQ4 hdet lo hi c hU hD' s hpole'
  have hag : ∀ y ∈ eigenField ED s, (g₁⁻¹ : Gal m₁ m₂ m₃) y = (g₂⁻¹ : Gal m₁ m₂ m₃) y := by
    refine agree_adjoin _ _ _ ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [hr₁ h hh, hr₂ h hh]
  have hx : (x : 𝕂) ∈ eigenField ED s := (mem_LField.1 x.2).1
  rw [← hL₁, ← hL₂, hg₁, hg₂, hag _ hx]

end Sep

end S45

end Circle
