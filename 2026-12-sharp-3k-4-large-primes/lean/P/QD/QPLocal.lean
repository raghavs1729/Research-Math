import P.QD.QPBridge
import P.QD.QPolesS
import P.QD.QPRestrict
import P.QC.QIntFinal

/-!
# QD/QPLocal — the norm of a polynomial section at a place with `v(T) = 1`

**`val_simple`**: for a polynomial section `Y ∈ 𝒰_T`, a lift `ι`, a set `Δ` of eigenforms with `d ≥ 1` and any
valuation `v` of `FT̄` trivial on `ℂ(P)` with `v(T) = 1`:

  `v((T^Q − 1) · θ̄(∏_{s∈Δ} ℓ^ι_s(Y))) ≤ 1`.

If `det G` is a `v`-unit every eigenvalue is integral (`QInt.integral_offS`); otherwise the place lies over a point of
`𝒮` and `QP.simple_S` applies. Padded indices are removed by `restrictED`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QP

open QC QC2 QD QD2 QD3 QInt

variable {m₁ m₂ m₃ : ℕ}

local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Kf" => Kzx m₁ m₂ m₃
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃
local notation "FTb" => AlgebraicClosure (FT m₁ m₂ m₃)

theorem psiK_zm1 (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) :
    QC2.psiK QM Q hG (zm1 m₁ m₂ m₃) = tF (Q : ℤ) - 1 := by
  rw [zm1, QC2.psiK_alg, map_sub, map_one, QC2.sigmaH_none, map_sub, map_one]
  rfl

/-- the eigenforms of the restriction -/
theorem lamL_restrict {T : Trio m₁ m₂ m₃} (ED : EigenData T) (ψb : 𝕂 →+* FTb) (i : Fin (restrictED ED).n)
    (h : Idx m₁ m₂ m₃ → FTb) : lamL (restrictED ED) ψb i h = lamL ED ψb (rEquiv ED i).1 h := rfl

theorem val_simple (hE : QuarterPolarExists) (hb : QuarterPolarB)
    (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n))
    (hd1 : ∀ s ∈ Δ, 1 ≤ ED.d s) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → R₀)
    (hU : fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q)
    (ι : 𝕂 →+* 𝕂) (hι : IsSubstLift Q ι)
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation FTb Γ)
    (hv : ∀ k : Fp m₁ m₂ m₃, v (algebraMap FTT FTb (cF k)) ≤ 1)
    (hT : v (algebraMap FTT FTb (tF 1)) = 1) :
    v (algebraMap FTT FTb (tF (Q : ℤ) - 1) *
      thetaBar QM Q hG (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c)))) ≤ 1 := by
  classical
  set alg := algebraMap FTT FTb with halg
  set ψb : 𝕂 →+* FTb := (thetaBar QM Q hG).comp ι with hψbdef
  have hψb : ∀ y : Kf, ψb (algebraMap Kf 𝕂 y) = alg (QC2.psiK QM Q hG y) := psib_alg QM Q hG hι
  set h : Idx m₁ m₂ m₃ → FTT := fun a => theta QM Q hG (fieldXRange QM.T Q lo hi c a) with hh
  have hmem : h ∈ substSpan (QC2.psiK QM Q hG) (Hgen QM.T) := theta_mem_substSpan QM Q hG ED Δ _ hU
  let w : Valuation FTT Γ := v.comap alg
  have hwt : ∀ k : ℤ, w (tF k) = 1 := fun k => by
    rw [← tF_zpow, map_zpow₀]
    show v (alg (tF 1)) ^ k = 1
    rw [hT, one_zpow]
  have hint : ∀ a, v (alg (h a)) ≤ 1 := by
    intro a
    show w (theta QM Q hG (fieldXRange QM.T Q lo hi c a)) ≤ 1
    rw [theta_fieldXRange]
    refine Valuation.map_sum_le w fun u _ => ?_
    rw [map_mul, hwt, mul_one]
    exact hv _
  have hprod : thetaBar QM Q hG (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))) =
      ∏ i ∈ rSet ED Δ, lamL (restrictED ED) ψb i (fun a => alg (h a)) := by
    rw [map_prod]
    rw [← prod_rSet ED Δ hd1 (fun s => thetaBar QM Q hG (lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lamL_restrict, thetaBar_lamT]
  rw [hprod]
  have hdetle : v (alg (GF QM Q).det) ≤ 1 := by
    have : (GF QM Q).det = algebraMap Lp FTT (QBun.Gm QM Q).det := by
      rw [GF_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [this]
    exact val_alg_le w hv _ fun k _ => (hwt k).le
  by_cases hdet : v (alg (GF QM Q).det) = 1
  · -- `det G` is a unit: every eigenvalue is integral
    rw [map_mul]
    refine mul_le_one ?_ (val_prod_le_one v _ _ fun i _ => ?_)
    · show w (tF (Q : ℤ) - 1) ≤ 1
      exact (Valuation.map_sub w _ _).trans (max_le (hwt _).le (by rw [map_one]))
    · refine integral_offS pDerExists QM (restrictED ED) (restrictED_d ED) Q hG ψb hψb Γ v hv h hmem
        (fun a => ?_) (Or.inr hdet) i
      rw [hT, one_zpow, one_zpow, max_self]
      exact hint a
  · -- a point of `𝒮`
    obtain ⟨i₀, -, hpol, -⟩ := polar_index QM.T SD.Rsp (restrictED ED) (restrictED_d ED) (Hgen QM.T) le_rfl
      (quarterPolar_of hE hb QM SD)
    have := simple_S chartCompare regOfVal hE hb QM SD (restrictED ED) (restrictED_d ED) i₀ hpol
      (fun Y hY => regSecE_of_val QM.T Y hY) Q hG ψb hψb Γ v hv hT (lt_of_le_of_ne hdetle hdet) h hmem hint
      (rSet ED Δ)
    rwa [psiK_zm1] at this

end Circle.QP
