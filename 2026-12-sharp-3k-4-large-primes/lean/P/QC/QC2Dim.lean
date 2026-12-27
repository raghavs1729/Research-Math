import P.QC.QC2Resp
import P.QA.UnitaryBound
import P.QA.Claim1

/-!
# QC/QC2Dim — `p_H = dim D − 2r ≥ 2` at the quarter (`w3-orbit.tex` l.8)

`dim H = D − 2r`, `2r = 2k + 2` (Q11, `QA.quarter_claim1_proof` from the proved `QA.quarterUnitaryRankBound`), and
`2k = dim E − dim rad ≤ dim E − 1 = D − 4` because the nonzero vector `v = genE ∈ E` lies in the radical of `ι_v S`
restricted to `E` (`S(v, w, v) = 0` by alternation). So `dim H ≥ 2`: `quarterDimH : QuarterDimH`.
-/

open MvPolynomial Circle Matrix

noncomputable section

namespace Circle.QC2

variable {m₁ m₂ m₃ : ℕ}

theorem contract_mulVec_self_alt {F : Type*} [Field F] [CharZero F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (e : Idx m₁ m₂ m₃ → F) : contract (altExtend g) e *ᵥ e = 0 := by
  funext v
  simp only [Matrix.mulVec, dotProduct, contract, Pi.zero_apply]
  set S := ∑ w, (∑ u, e u * altExtend g u v w) * e w
  have h13 : ∀ u w, altExtend g u v w = -altExtend g w v u := fun u w => by
    rw [altExtend_swap12 _ u v w, altExtend_swap23 _ v u w, altExtend_swap12 _ v w u]; ring
  have hS : S = -S := by
    simp only [S, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h13 a b]; ring
  have : (2 : F) * S = 0 := by linear_combination hS
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

instance instCharZeroKx : CharZero (Kx m₁ m₂ m₃) :=
  charZero_of_injective_algebraMap (algebraMap ℂ _).injective

theorem genE_ne_zero (QM : QuarterModel m₁ m₂ m₃) : (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) ≠ 0 := by
  classical
  obtain ⟨c₁, -, -⟩ := QM.counts
  set v₀ : Idx m₁ m₂ m₃ := Sum.inl ⟨0, by omega⟩
  set v₁ : Idx m₁ m₂ m₃ := Sum.inl ⟨1, by omega⟩
  set s := Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v₀)
  have hv₀ : v₀ ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hv₁ : v₁ ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hcard : ((s.card : ℕ) : Kx m₁ m₂ m₃) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨v₀, hv₀⟩).ne'
  intro h0
  have h := congrFun h0 v₀
  simp only [genE, Pi.zero_apply] at h
  -- `card · x_{v₀} = Σ_{w ∈ s} x_w` as polynomials
  have hpoly : (s.card : MvPolynomial (Idx m₁ m₂ m₃) ℂ) * X v₀ - ∑ w ∈ s, X w = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃)
    rw [map_zero, map_sub, map_mul, map_natCast, map_sum]
    have e : genPt v₀ - (∑ w ∈ s, genPt w) / (s.card : Kx m₁ m₂ m₃) = 0 := h
    have e2 : (s.card : Kx m₁ m₂ m₃) * genPt v₀ - ∑ w ∈ s, genPt w = 0 := by
      field_simp at e; linear_combination e
    simpa only [genPt] using e2
  have hne : v₀ ≠ v₁ := by simp [v₀, v₁]
  have hc := congrArg (MvPolynomial.eval (fun w => if w = v₁ then (1 : ℂ) else 0)) hpoly
  rw [map_sub, map_mul, map_natCast, map_sum, MvPolynomial.eval_X, map_zero, if_neg hne, mul_zero,
    zero_sub, neg_eq_zero] at hc
  simp only [MvPolynomial.eval_X] at hc
  rw [Finset.sum_ite_eq' s v₁ (fun _ => (1 : ℂ)), if_pos hv₁] at hc
  exact one_ne_zero hc

/-- **`p_H ≥ 2`** -/
theorem quarterDimH : QuarterDimH := by
  intro m₁ m₂ m₃ QM
  obtain ⟨c₁, c₂, c₃⟩ := QM.counts
  have h₁ : 0 < m₁ := by omega
  have h₂ : 0 < m₂ := by omega
  have h₃ : 0 < m₃ := by omega
  obtain ⟨hR, -⟩ := QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM
  have hH : Module.finrank (Kzx m₁ m₂ m₃) (Hgen QM.T) = Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T :=
    QC.finrank_ker_eq (omegaGen QM.T)
  have hz := finrank_zeroSum (F := Kx m₁ m₂ m₃) h₁ h₂ h₃
  -- `genE` lies in the restricted radical
  set M := contract (QM.T.Sexp (F := Kx m₁ m₂ m₃)) genE
  have hmem : (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) ∈ restrictRad M zeroSum := by
    refine ⟨genE_mem h₁ h₂ h₃, fun w _ => ?_⟩
    rw [show M *ᵥ genE = 0 from contract_mulVec_self_alt _ _, dotProduct_zero]
  have hrad : 1 ≤ Module.finrank (Kx m₁ m₂ m₃) (restrictRad M zeroSum) := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    rw [h0, Submodule.mem_bot] at hmem
    exact genE_ne_zero QM hmem
  have hk : twoK QM.T = Module.finrank (Kx m₁ m₂ m₃) (zeroSum : Submodule (Kx m₁ m₂ m₃) _) -
      Module.finrank (Kx m₁ m₂ m₃) (restrictRad M zeroSum) := rfl
  have hD : Fintype.card (Idx m₁ m₂ m₃) = m₁ + m₂ + m₃ := by
    simp only [Fintype.card_sum, Fintype.card_fin]; ring
  omega

/-- **the field `orbit`, corrected**, with `p_H ≥ 2` proved -/
theorem quarter_orbit_field'' (hT : QuarterTangency) (hE : QuarterPolarExists) (hb : QuarterPolarB)
    (hBS : QuarterBundleStep) (hGI : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), QC.QuarterGroupInput QM)
    (hcp : QuarterCP) (hM : QuarterMultOne) : QuarterOrbitD :=
  quarter_orbit_field' hT hE hb hBS hGI hcp quarterDimH hM

end Circle.QC2
