import P.QD.QD3Poles
import P.QC.QIntCases

/-!
# QD/QPBridge — from the setting (`K̄`, a lift `ι` of `z ↦ T^Q`) to the quarter integral's (`FT = Frac ℂ(P)[T,T⁻¹]`, `ψb`)

* `theta0 : ℂ[T,x] → FT`, `T ↦ T`, `x ↦ G(T)ᵗP` (`mapP ∘ substX`), injective (`theta0_injective`: `ℂ[T,x]` is integral
  over the image of `z ↦ T^Q`, on which `theta0` is the injective `psiH`);
* `theta : ℂ(T,x) → FT`, `theta ∘ (z ↦ T^Q) = QC2.psiK` (`theta_psiK`);
* `thetaBar : K̄ → FT̄` over `theta`; for a lift `ι`, `ψb = thetaBar ∘ ι` extends `QC2.psiK` (`psib_alg`);
* `thetaBar (lamT ED ι s (toBar Y)) = lamL ED ψb s (theta ∘ Y)` (`thetaBar_lamT`);
* `theta ∘ Y ∈ substSpan ψ H` for `Y ∈ 𝒰_T` (`theta_mem_substSpan`);
* `theta (pOfX a) = P_a` (`theta_pOfX`), hence the image of a polynomial section (`theta_fieldXRange`).
-/

open MvPolynomial Circle Matrix

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QP

open QC QC2 QD QD2 QD3 QInt

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Kf" => Kzx m₁ m₂ m₃
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃
local notation "FTb" => AlgebraicClosure (FT m₁ m₂ m₃)

/-- `f ↦ f(T, G(T)ᵗP)` -/
def theta0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : 𝒜 →+* FTT :=
  (algebraMap Lp FTT).comp ((mapP : LaurentPolynomial R₀ →+* Lp).comp (substX T Q).toRingHom)

theorem theta0_apply (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (f : 𝒜) :
    theta0 T Q f = algebraMap Lp FTT (mapP (substX T Q f)) := rfl

theorem theta0_psi (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (f : 𝒜) :
    theta0 T Q (psi Q f) = psiH T Q f := by
  rw [theta0_apply, substX_psi]
  show _ = algebraMap Lp FTT (sigmaH T Q f)
  rw [sigmaH_apply, substLaurent_eq]

/-- every polynomial is integral over the image of `z ↦ T^Q` -/
theorem psi_integralElem (Q : ℕ) (hQ : 0 < Q) (f : 𝒜) :
    (psi (σ := Idx m₁ m₂ m₃) Q).toRingHom.IsIntegralElem f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have : (C c : 𝒜) = (psi (σ := Idx m₁ m₂ m₃) Q).toRingHom (C c) := by
      simp [psi]
    rw [this]
    exact RingHom.isIntegralElem_map _
  | add f g hf hg => exact RingHom.IsIntegralElem.add _ hf hg
  | mul_X f o hf =>
    refine RingHom.IsIntegralElem.mul _ hf ?_
    rcases o with _ | a
    · refine ⟨Polynomial.X ^ Q - Polynomial.C (X none), Polynomial.monic_X_pow_sub_C _ hQ.ne', ?_⟩
      simp [psi]
    · have : (X (some a) : 𝒜) = (psi (σ := Idx m₁ m₂ m₃) Q).toRingHom (X (some a)) := by
        simp [psi]
      rw [this]
      exact RingHom.isIntegralElem_map _

set_option maxHeartbeats 800000 in
theorem theta0_injective (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) :
    Function.Injective (theta0 QM.T Q) := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  rw [injective_iff_map_eq_zero]
  intro f hf
  set ψ := (psi (σ := Idx m₁ m₂ m₃) Q).toRingHom with hψ
  have key : ∀ n : ℕ, ∀ p : Polynomial 𝒜, p.natDegree ≤ n → p ≠ 0 → p.eval₂ ψ f = 0 → f = 0 := by
    intro n
    induction n with
    | zero =>
      intro p hp hp0 he
      have hpc : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hp
      rw [hpc, Polynomial.eval₂_C] at he
      have h1 : theta0 QM.T Q (ψ (p.coeff 0)) = 0 := by rw [he, map_zero]
      have h2 : p.coeff 0 = 0 := psiH_injective QM Q hG
        (((theta0_psi QM.T Q (p.coeff 0)).symm.trans h1).trans (map_zero _).symm)
      exact absurd (by rw [hpc, h2, Polynomial.C_0]) hp0
    | succ n ih =>
      intro p hp hp0 he
      have hsplit : p = p.divX * Polynomial.X + Polynomial.C (p.coeff 0) := (Polynomial.divX_mul_X_add p).symm
      have he' : p.divX.eval₂ ψ f * f + ψ (p.coeff 0) = 0 := by
        rw [hsplit] at he
        simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] using he
      have h1 : theta0 QM.T Q (ψ (p.coeff 0)) = 0 := by
        have e1 : ψ (p.coeff 0) = -(p.divX.eval₂ ψ f * f) := eq_neg_of_add_eq_zero_right he'
        rw [e1, RingHom.map_neg, RingHom.map_mul, hf, mul_zero, neg_zero]
      have h2 : p.coeff 0 = 0 := psiH_injective QM Q hG
        (((theta0_psi QM.T Q (p.coeff 0)).symm.trans h1).trans (map_zero _).symm)
      rw [h2, RingHom.map_zero, add_zero] at he'
      rcases mul_eq_zero.1 he' with h3 | h3
      · have hd0 : p.divX ≠ 0 := by
          intro h0
          apply hp0
          rw [hsplit, h0, h2]; simp
        have hdeg : p.divX.natDegree ≤ n := by
          rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
        exact ih p.divX hdeg hd0 h3
      · exact h3
  obtain ⟨p, hpm, hp⟩ := psi_integralElem Q hQ f
  exact key p.natDegree p le_rfl hpm.ne_zero hp

/-- `ℂ(T,x) → FT` -/
def theta (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) : Kf →+* FTT :=
  IsFractionRing.lift (theta0_injective QM Q hG)

theorem theta_alg (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) (f : 𝒜) :
    theta QM Q hG (algebraMap 𝒜 Kf f) = theta0 QM.T Q f :=
  IsFractionRing.lift_algebraMap _ _

theorem theta_psiK (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (hQ : 0 < Q) (y : Kf) : theta QM Q hG (QD2.psiK Q hQ y) = QC2.psiK QM Q hG y := by
  have : (theta QM Q hG).comp (QD2.psiK Q hQ) = QC2.psiK QM Q hG := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors 𝒜)
    ext f
    · simp only [RingHom.comp_apply]
      rw [QD2.psiK_algebraMap, theta_alg, theta0_psi, QC2.psiK_alg]
      rfl
    · simp only [RingHom.comp_apply]
      rw [QD2.psiK_algebraMap, theta_alg, theta0_psi, QC2.psiK_alg]
      rfl
  exact congrArg (fun φ => φ y) this

/-- `ℂ(T,x)` acts on `FT̄` through `theta` -/
def algTheta (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) : Algebra Kf FTb :=
  ((algebraMap FTT FTb).comp (theta QM Q hG)).toAlgebra

/-- `K̄ → FT̄` over `theta` -/
def thetaBar (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) : 𝕂 →+* FTb :=
  letI := algTheta QM Q hG
  (IsAlgClosed.lift : 𝕂 →ₐ[Kf] FTb).toRingHom

theorem thetaBar_alg (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) (y : Kf) :
    thetaBar QM Q hG (algebraMap Kf 𝕂 y) = algebraMap FTT FTb (theta QM Q hG y) := by
  letI := algTheta QM Q hG
  exact (IsAlgClosed.lift : 𝕂 →ₐ[Kf] FTb).commutes y

/-- for a lift `ι` of `z ↦ T^Q`, `thetaBar ∘ ι` extends `QC2.psiK` -/
theorem psib_alg (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    {ι : 𝕂 →+* 𝕂} (hι : IsSubstLift Q ι) (y : Kf) :
    ((thetaBar QM Q hG).comp ι) (algebraMap Kf 𝕂 y) = algebraMap FTT FTb (QC2.psiK QM Q hG y) := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  rw [RingHom.comp_apply, subst_lift_algebraMap hQ hι, thetaBar_alg, theta_psiK]

/-- the transported eigenforms -/
theorem thetaBar_lamT (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (ED : EigenData QM.T) (ι : 𝕂 →+* 𝕂) (s : Fin ED.n) (Y : Idx m₁ m₂ m₃ → Kf) :
    thetaBar QM Q hG (lamT ED ι s (toBar Y)) =
      lamL ED ((thetaBar QM Q hG).comp ι) s (fun a => algebraMap FTT FTb (theta QM Q hG (Y a))) := by
  classical
  rw [lamT, lamL, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsingle : (Pi.single a 1 : Idx m₁ m₂ m₃ → 𝕂) = fun b => if a = b then 1 else 0 := by
    funext b
    simp only [Pi.single_apply]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  rw [map_mul, toBar, thetaBar_alg, mul_comm, RingHom.comp_apply, hsingle]

theorem quarterU_le (T : Trio m₁ m₂ m₃) (ED : EigenData T) (Δ : Finset (Fin ED.n)) :
    quarterU ED Δ ≤ Hgen T :=
  Submodule.span_le.2 fun _ h => h.1

/-- the image of `𝒰_T` lies in the substituted span of `H` -/
theorem theta_mem_substSpan (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (ED : EigenData QM.T) (Δ : Finset (Fin ED.n)) (Y : Idx m₁ m₂ m₃ → Kf) (hY : Y ∈ quarterUQ ED Δ Q) :
    (fun a => theta QM Q hG (Y a)) ∈ substSpan (QC2.psiK QM Q hG) (Hgen QM.T) := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y₀, hY₀, rfl⟩ := hx
    refine Submodule.subset_span ⟨_, quarterU_le QM.T ED Δ hY₀, ?_⟩
    funext a
    show QC2.psiK QM Q hG (algebraMap 𝒜 Kf (Y₀ a)) = theta QM Q hG (algebraMap 𝒜 Kf (substTQ Q (Y₀ a)))
    rw [theta_alg, QC2.psiK_alg]
    exact (theta0_psi QM.T Q (Y₀ a)).symm
  | zero =>
    have : (fun a => theta QM Q hG ((0 : Idx m₁ m₂ m₃ → Kf) a)) = 0 := by funext a; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun a => theta QM Q hG ((x + y) a)) =
        (fun a => theta QM Q hG (x a)) + fun a => theta QM Q hG (y a) := by funext a; simp
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have : (fun a => theta QM Q hG ((c • x) a)) = theta QM Q hG c • fun a => theta QM Q hG (x a) := by
      funext a; simp
    rw [this]; exact Submodule.smul_mem _ _ hx

/-! ### the coordinates `p` -/

theorem theta_varT (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) :
    theta QM Q hG (Trio.varT : Kf) = tF 1 := by
  show theta QM Q hG (algebraMap 𝒜 Kf (X none)) = _
  rw [theta_alg, theta0_apply]
  have : substX QM.T Q (X none : 𝒜) = LaurentPolynomial.T 1 := by simp [substX]
  rw [this, mapP_T]
  rfl

theorem theta_const (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) (c : ℂ) :
    theta QM Q hG (algebraMap ℂ Kf c) = cF (algebraMap ℂ (Fp m₁ m₂ m₃) c) := by
  rw [IsScalarTower.algebraMap_apply ℂ 𝒜 Kf, theta_alg, theta0_apply]
  have : substX QM.T Q (algebraMap ℂ 𝒜 c) = LaurentPolynomial.C (MvPolynomial.C c : R₀) := by
    rw [AlgHom.commutes]; rfl
  rw [this, mapP_C]
  rfl

theorem theta_varX (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (a : Idx m₁ m₂ m₃) :
    theta QM Q hG (Trio.varX a : Kf) = ∑ a', cF (pvec a') * GF QM Q a' a := by
  show theta QM Q hG (algebraMap 𝒜 Kf (X (some a))) = _
  rw [theta_alg, theta0_apply]
  have : substX QM.T Q (X (some a) : 𝒜) = ∑ a', LaurentPolynomial.C (MvPolynomial.X a' : R₀) * g0 QM.T Q a' a := by
    simp [substX, xs0]
  rw [this, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [map_mul, map_mul, mapP_C, mapP_g0]
  rfl

theorem theta_Gmat (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (a' a : Idx m₁ m₂ m₃) :
    theta QM Q hG (QM.T.Gmat Q (fun _ => true) a' a) = GF QM Q a' a := by
  show _ = algebraMap Lp FTT (gLaurent QM.T Q a' a)
  simp only [Trio.Gmat, gLaurent]
  split_ifs
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_mul, map_zpow₀, theta_varT, theta_const, tF_zpow]
    rfl
  · rw [map_zero, map_zero]

theorem det_Gmat_ne_zero (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) :
    (QM.T.Gmat Q (fun _ => true)).transpose.det ≠ 0 := by
  obtain ⟨K, P, hP, -, hK⟩ := exists_detPoly QM Q hG
  intro h0
  rw [h0, mul_zero] at hK
  have h1 : Polynomial.aeval (X none : 𝒜) P = 0 := by
    have h2 : algebraMap 𝒜 Kf (Polynomial.aeval (X none : 𝒜) P) = 0 := by
      rw [algebraMap_aeval_X_none]; exact hK.symm
    exact (map_eq_zero_iff _ (IsFractionRing.injective 𝒜 Kf)).1 h2
  have h3 := toRat_specP_substX_aeval QM.T Q (fun _ => 0) P
  rw [h1, map_zero, map_zero, map_zero] at h3
  exact hP ((map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)).1 h3.symm)

/-- **`theta (p_a) = P_a`** -/
theorem theta_pOfX (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (a : Idx m₁ m₂ m₃) : theta QM Q hG (QM.T.pOfX Q (fun _ => true) a) = cF (pvec a) := by
  classical
  set M := (QM.T.Gmat Q (fun _ => true)).transpose with hM
  have hd : M.det ≠ 0 := det_Gmat_ne_zero QM Q hG
  set N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) FTT := (GF QM Q).transpose with hN
  have hMN : M.map (theta QM Q hG) = N := by
    ext i j; simp only [Matrix.map_apply, hM, hN, Matrix.transpose_apply, theta_Gmat]
  have hNd : IsUnit N.det := by
    rw [← hMN, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero _).2 hd)
  have h1 : M *ᵥ QM.T.pOfX Q (fun _ => true) = Trio.varX := by
    rw [Trio.pOfX, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mulVec]
  have h2 : N *ᵥ (fun b => theta QM Q hG (QM.T.pOfX Q (fun _ => true) b)) = N *ᵥ fun b => cF (pvec b) := by
    funext i
    have e := congrArg (theta QM Q hG) (congrFun h1 i)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul] at e
    simp only [Matrix.mulVec, dotProduct]
    rw [theta_varX] at e
    rw [← hMN]
    simp only [Matrix.map_apply]
    rw [e]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hM, Matrix.transpose_apply, theta_Gmat]
    ring
  have h3 := congrArg (fun y => N⁻¹ *ᵥ y) h2
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hNd, Matrix.one_mulVec] at h3
  exact congrFun h3 a

/-- constants `ℂ(P) → FT` as a ring homomorphism -/
def cFhom : Fp m₁ m₂ m₃ →+* FTT := (algebraMap Lp FTT).comp LaurentPolynomial.C

theorem theta_aeval_pOfX (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) (q : R₀) :
    theta QM Q hG (aeval (QM.T.pOfX Q (fun _ => true)) q) = cF (algebraMap R₀ (Fp m₁ m₂ m₃) q) := by
  have : (theta QM Q hG).comp (aeval (QM.T.pOfX Q (fun _ => true)) : R₀ →ₐ[ℂ] Kf).toRingHom =
      (cFhom (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comp (algebraMap R₀ (Fp m₁ m₂ m₃)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [theta_const, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rfl
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rw [theta_pOfX]
      rfl
  exact congrArg (fun φ => φ q) this

/-- **the image of a polynomial section** -/
theorem theta_fieldXRange (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → R₀) (a : Idx m₁ m₂ m₃) :
    theta QM Q hG (fieldXRange QM.T Q lo hi c a) =
      ∑ u ∈ Finset.Icc (lo a) (hi a), cF (algebraMap R₀ (Fp m₁ m₂ m₃) (c a u)) * tF u := by
  rw [fieldXRange, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_zpow₀, theta_aeval_pOfX, theta_varT, tF_zpow]

end Circle.QP
