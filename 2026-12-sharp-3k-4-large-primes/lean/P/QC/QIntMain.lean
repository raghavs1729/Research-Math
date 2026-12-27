import P.QC.QIntS
import P.QC.QIntDer

/-!
# QC/QIntMain — `lem:w3-integral` (`QC2.QuarterIntegral`) from its pieces

`quarterIntegral_of'`: from `ChartCompare`, `RegOfVal`, the chart-regular lattice statement and `lem:w3-polar`(a),(b)
(`QuarterPolarExists`, `QuarterPolarB`). Case split on the place: `v(T) ≠ 1` or `det G` a unit (`integral_offS`),
else a point of `𝒮` (`integral_S`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QInt

open QC2

theorem quarterIntegral_of' (hCC : ChartCompare) (hRV : RegOfVal)
    (hRS : ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃), Y ∈ Hgen T →
      (∀ a, val (φ (ι (Y a))) ≤ 1) → RegSecE (Hgen T) (fun a => ι (Y a)))
    (hE : QuarterPolarExists) (hb : QuarterPolarB) : QuarterIntegral := by
  intro m₁ m₂ m₃ QM SD ED hd i₀ _ hpol
  refine ⟨1, 0, one_pos, ?_⟩
  intro Q _ _ _ hG ψb hψb Γ _ v hv h hh hint s hs
  classical
  show v (lamL ED ψb s (fun a => algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) (h a))) ≤ 1
  by_cases hc : v (algebraMap (FT m₁ m₂ m₃) _ (tF 1)) ≠ 1 ∨
      v (algebraMap (FT m₁ m₂ m₃) _ (GF QM Q).det) = 1
  · exact integral_offS pDerExists QM ED hd Q hG ψb hψb Γ v hv h hh hint hc s
  · push_neg at hc
    obtain ⟨hT, hdet⟩ := hc
    let w : Valuation (FT m₁ m₂ m₃) Γ :=
      v.comap (algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)))
    have hwt : ∀ k : ℤ, w (tF k) = 1 := fun k => by
      rw [← tF_zpow, map_zpow₀]
      show v (algebraMap (FT m₁ m₂ m₃) _ (tF 1)) ^ k = 1
      rw [hT, one_zpow]
    have hle : v (algebraMap (FT m₁ m₂ m₃) _ (GF QM Q).det) ≤ 1 := by
      have : (GF QM Q).det = algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
          (QBun.Gm QM Q).det := by
        rw [GF_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rw [this]
      exact val_alg_le w hv _ fun k _ => (hwt k).le
    refine integral_S hCC hRV hE hb QM SD ED hd i₀ hpol (fun Y hY => hRS QM.T Y hY) Q hG ψb hψb Γ v hv hT
      (lt_of_le_of_ne hle hdet) h hh (fun a => ?_) s hs
    have := hint a
    have hT' : v (algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃))
        (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T 1))) = 1 := hT
    rw [hT'] at this
    simpa using this

end Circle.QInt

#print axioms Circle.QInt.quarterIntegral_of'
