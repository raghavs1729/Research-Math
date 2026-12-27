import P.QA.BlockVals
import P.QA.SecondMod
import P.QA.FhatRank

/-!
# QA/BSetup — tools for the block elimination at `z = 1`

* `conj_ctrS`: entries of `Pᵀ (ι_x Φ) P'` are values of `Φ`;
* `rank_K0_le`: if all minors of order `> ρ` of every `ι_x Φ` vanish over `O`, then `ι_x Φ + ε ι_y Φ` has rank `≤ ρ` over
  the fraction field, for every `ε`;
* `exists_inv_of_const`: a square matrix over `O` whose constant term is invertible has an inverse.
-/

open Matrix Circle PowerSeries

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ}

section gen

variable {O : Type*} [CommRing O]

local notation "ι" => Idx m₁ m₂ m₃

theorem conj_ctrS {a b : Type*} (Φ : ι → ι → ι → O) (x : ι → O) (P : Matrix ι a O) (P' : Matrix ι b O) (i : a)
    (j : b) : (Pᵀ * Fuchs.ctrS Φ x * P') i j = tR Φ x (fun k => P k i) (fun k => P' k j) := by
  simp only [Matrix.mul_apply, transpose_apply, Fuchs.ctrS, tR, Finset.sum_mul, Finset.mul_sum]
  calc ∑ d, ∑ c, ∑ u, P c i * (x u * Φ u c d) * P' d j = ∑ c, ∑ d, ∑ u, P c i * (x u * Φ u c d) * P' d j :=
        Finset.sum_comm
    _ = ∑ c, ∑ u, ∑ d, P c i * (x u * Φ u c d) * P' d j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u, ∑ c, ∑ d, P c i * (x u * Φ u c d) * P' d j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ctrS_lin (Φ : ι → ι → ι → O) (x y : ι → O) (a b : O) :
    Fuchs.ctrS Φ (a • x + b • y) = a • Fuchs.ctrS Φ x + b • Fuchs.ctrS Φ y := by
  ext v w
  simp only [Fuchs.ctrS, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ctrS_skew {Φ : ι → ι → ι → O} (h : ∀ a b d, Φ a d b = -Φ a b d) (x : ι → O) :
    (Fuchs.ctrS Φ x)ᵀ = -Fuchs.ctrS Φ x := by
  ext v w
  simp only [transpose_apply, Fuchs.ctrS, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [h, mul_neg]

end gen

/-- the rank bound over the fraction field -/
theorem rank_K0_le {O K₀ : Type*} [CommRing O] [IsDomain O] [Field K₀] [Algebra O K₀] [IsFractionRing O K₀]
    {Φ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → O} {ρ : ℕ}
    (h : ∀ (x : Idx m₁ m₂ m₃ → O) (t : ℕ), ρ < t → ∀ r c : Fin t → Idx m₁ m₂ m₃, ((Fuchs.ctrS Φ x).submatrix r c).det = 0)
    (x y : Idx m₁ m₂ m₃ → O) (ε : K₀) :
    ((Fuchs.ctrS Φ x).map (algebraMap O K₀) + ε • (Fuchs.ctrS Φ y).map (algebraMap O K₀)).rank ≤ ρ := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) ε
  have hb' : algebraMap O K₀ b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have e : algebraMap O K₀ b • ((Fuchs.ctrS Φ x).map (algebraMap O K₀) +
      (algebraMap O K₀ a / algebraMap O K₀ b) • (Fuchs.ctrS Φ y).map (algebraMap O K₀)) =
      (Fuchs.ctrS Φ (b • x + a • y)).map (algebraMap O K₀) := by
    rw [ctrS_lin, Matrix.map_add _ (map_add _), smul_add, smul_smul, mul_div_cancel₀ _ hb']
    congr 1 <;> ext i j <;> simp [Matrix.map_apply, Matrix.smul_apply]
  rw [← Fuchs.rank_smul_ne_zero hb', e]
  by_contra hlt
  push Not at hlt
  obtain ⟨r, c, hrc⟩ := Fuchs.exists_det_submatrix_ne_zero _ (ρ + 1) hlt
  apply hrc
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h _ _ (Nat.lt_succ_self ρ), map_zero]

/-- inverse from the constant term -/
theorem exists_inv_of_const {L : Type*} [Field L] {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a]
    [DecidableEq a] (e : a ≃ n) (Θ : Matrix n a L⟦X⟧)
    (h : ∀ c : a → L, Θ.map (constantCoeff (R := L)) *ᵥ c = 0 → c = 0) :
    ∃ Θi : Matrix a n L⟦X⟧, Θ * Θi = 1 ∧ Θi * Θ = 1 := by
  set Θs := Θ.submatrix id e.symm
  have h0 : IsUnit (Θs.map (constantCoeff (R := L))) := by
    rw [← mulVec_injective_iff_isUnit]
    intro c c' hcc
    have h1 := h (fun i => c (e i) - c' (e i)) (by
      have : Θ.map (constantCoeff (R := L)) *ᵥ (fun i => c (e i) - c' (e i)) =
          Θs.map (constantCoeff (R := L)) *ᵥ (c - c') := by
        funext k
        simp only [mulVec, dotProduct, Matrix.map_apply, Θs, submatrix_apply, id, Pi.sub_apply]
        rw [← Equiv.sum_comp e.symm]
        simp
      rw [this, mulVec_sub, hcc, sub_self])
    funext k
    have := congrFun h1 (e.symm k)
    simpa [sub_eq_zero] using this
  have hu : IsUnit Θs.det := by
    refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
    have : constantCoeff Θs.det = (Θs.map (constantCoeff (R := L))).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [this]
    exact (isUnit_iff_isUnit_det _).mp h0
  refine ⟨(Θs⁻¹).submatrix e id, ?_, ?_⟩
  · have := mul_nonsing_inv Θs hu
    refine Matrix.ext fun i j => ?_
    have h2 := congrFun (congrFun this i) j
    refine Eq.trans ?_ h2
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e.symm]
    simp [Θs]
  · have := nonsing_inv_mul Θs hu
    refine Matrix.ext fun i j => ?_
    have h2 := congrFun (congrFun this (e i)) (e j)
    simp only [Matrix.one_apply, e.apply_eq_iff_eq] at h2
    refine Eq.trans ?_ h2
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp [Θs]

end QA
