import P.QD.QPLocal

/-!
# QD/QPFrame — the norm of a polynomial section at a place with `v(T) ≠ 1` (`w3-norm.tex` l.139–142)

**`val_frame`**: if `T^{-m} Y` is integral in the frame of `𝒟` at a place `v` with `v(T) ≠ 1`, then every transported
eigenvalue has `v(ℓ^ι_s(Y)) ≤ v(T)^m` (`QInt.integral_offS`: all eigenvalues of a frame-integral section are
integral), hence `v(θ̄ ∏_{s∈Δ} ℓ^ι_s(Y)) ≤ (v(T)^m)^{|Δ|}`.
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

theorem val_prod_le {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {ι : Type*} (s : Finset ι) (f : ι → K) (b : ι → Γ) (hf : ∀ i ∈ s, v (f i) ≤ b i) :
    v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul]
    exact mul_le_mul' (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- the valuation of a coordinate of a polynomial section -/
theorem val_field_le (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → R₀)
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation FTb Γ)
    (hv : ∀ k : Fp m₁ m₂ m₃, v (algebraMap FTT FTb (cF k)) ≤ 1) (a : Idx m₁ m₂ m₃) (b : Γ)
    (hb : ∀ u ∈ Finset.Icc (lo a) (hi a), v (algebraMap FTT FTb (tF 1)) ^ u ≤ b) :
    v (algebraMap FTT FTb (theta QM Q hG (fieldXRange QM.T Q lo hi c a))) ≤ b := by
  rw [theta_fieldXRange, map_sum]
  refine Valuation.map_sum_le v fun u hu => ?_
  rw [map_mul, map_mul, ← tF_zpow, map_zpow₀, map_zpow₀]
  calc v (algebraMap FTT FTb (cF _)) * v (algebraMap FTT FTb (tF 1)) ^ u
      ≤ 1 * v (algebraMap FTT FTb (tF 1)) ^ u := mul_le_mul' (hv _) le_rfl
    _ = v (algebraMap FTT FTb (tF 1)) ^ u := one_mul _
    _ ≤ b := hb u hu

theorem val_frame (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n))
    (hd1 : ∀ s ∈ Δ, 1 ≤ ED.d s) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → R₀)
    (hU : fieldXRange QM.T Q lo hi c ∈ quarterUQ ED Δ Q)
    (ι : 𝕂 →+* 𝕂) (hι : IsSubstLift Q ι)
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation FTb Γ)
    (hv : ∀ k : Fp m₁ m₂ m₃, v (algebraMap FTT FTb (cF k)) ≤ 1)
    (hx : v (algebraMap FTT FTb (tF 1)) ≠ 1) (m : ℤ)
    (hint : ∀ a, v (algebraMap FTT FTb (tF 1)) ^ (-m) *
        v (algebraMap FTT FTb (theta QM Q hG (fieldXRange QM.T Q lo hi c a))) ≤
      max (v (algebraMap FTT FTb (tF 1)) ^ QBun.Bz QM Q a) (v (algebraMap FTT FTb (tF 1)) ^ QBun.Ez QM Q a)) :
    v (thetaBar QM Q hG (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c)))) ≤
      (v (algebraMap FTT FTb (tF 1)) ^ m) ^ Δ.card := by
  classical
  set alg := algebraMap FTT FTb with halg
  set x : Γ := v (alg (tF 1)) with hxdef
  have hx0 : x ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (tF_ne_zero 1))
  set ψb : 𝕂 →+* FTb := (thetaBar QM Q hG).comp ι with hψbdef
  have hψb : ∀ y : Kf, ψb (algebraMap Kf 𝕂 y) = alg (QC2.psiK QM Q hG y) := psib_alg QM Q hG hι
  set h : Idx m₁ m₂ m₃ → FTT := fun a => theta QM Q hG (fieldXRange QM.T Q lo hi c a) with hh
  have hmem : h ∈ substSpan (QC2.psiK QM Q hG) (Hgen QM.T) := theta_mem_substSpan QM Q hG ED Δ _ hU
  set h' : Idx m₁ m₂ m₃ → FTT := (tF (-m) : FTT) • h with hh'
  have hmem' : h' ∈ substSpan (QC2.psiK QM Q hG) (Hgen QM.T) := Submodule.smul_mem _ _ hmem
  have hvt : v (alg (tF (-m))) = x ^ (-m) := by rw [← tF_zpow, map_zpow₀, map_zpow₀]
  have hint' : ∀ a, v (alg (h' a)) ≤ max (x ^ QBun.Bz QM Q a) (x ^ QBun.Ez QM Q a) := by
    intro a
    have : alg (h' a) = alg (tF (-m)) * alg (h a) := by
      rw [hh', Pi.smul_apply, smul_eq_mul, map_mul]
    rw [this, map_mul, hvt]
    exact hint a
  have hlam : ∀ i : Fin (restrictED ED).n, v (lamL (restrictED ED) ψb i (fun a => alg (h a))) ≤ x ^ m := by
    intro i
    have h1 := integral_offS pDerExists QM (restrictED ED) (restrictED_d ED) Q hG ψb hψb Γ v hv h' hmem'
      hint' (Or.inl hx) i
    have e : lamL (restrictED ED) ψb i (fun a => alg (h' a)) =
        alg (tF (-m)) * lamL (restrictED ED) ψb i (fun a => alg (h a)) := by
      rw [lamL, lamL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hh', Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    rw [e, map_mul, hvt] at h1
    calc v (lamL (restrictED ED) ψb i (fun a => alg (h a)))
        = x ^ m * (x ^ (-m) * v (lamL (restrictED ED) ψb i (fun a => alg (h a)))) := by
          rw [← mul_assoc, ← zpow_add₀ hx0, add_neg_cancel, zpow_zero, one_mul]
      _ ≤ x ^ m * 1 := mul_le_mul' le_rfl h1
      _ = x ^ m := mul_one _
  have hprod : thetaBar QM Q hG (∏ s ∈ Δ, lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))) =
      ∏ i ∈ rSet ED Δ, lamL (restrictED ED) ψb i (fun a => alg (h a)) := by
    rw [map_prod]
    rw [← prod_rSet ED Δ hd1 (fun s => thetaBar QM Q hG (lamT ED ι s (toBar (fieldXRange QM.T Q lo hi c))))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lamL_restrict, thetaBar_lamT]
  rw [hprod]
  refine (val_prod_le v _ _ (fun _ => x ^ m) fun i _ => hlam i).trans ?_
  have hc := prod_rSet ED Δ hd1 (fun _ => x ^ m)
  rw [hc, Finset.prod_const]

end Circle.QP
