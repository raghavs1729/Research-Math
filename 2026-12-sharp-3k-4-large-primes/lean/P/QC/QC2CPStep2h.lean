import P.QC.QC2CPChain

/-!
# QC/QC2CPStep2h — step 2, homogeneity (`CPStep2h`, w3-orbit.tex l.238)

`𝖥` is homogeneous in `P` of the degree of `c₀` in `x`: the scaling `P ↦ cP` of `ℂ(P)` (`thetaP`), extended
to `ℂ(P)(T)` fixing `T` (`thetaT`), intertwines `ψ` with the scaling `x ↦ c x` of `ℂ(z,x)` (`thetaT_psiK`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QC2.CP

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃
local notation "Fq" => Fp m₁ m₂ m₃
local notation "ι" => Idx m₁ m₂ m₃
local notation "PR" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-! ## the scaling `P ↦ cP` of `ℂ(P)` -/

/-- `P_a ↦ c P_a` on `ℂ[P]` -/
def scaleP (c : ℂ) : PR →ₐ[ℂ] PR := aeval fun a => C c * X a

theorem scaleP_X (c : ℂ) (a : ι) : scaleP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c (X a) = C c * X a := by
  simp [scaleP]

theorem scaleP_comp (c d : ℂ) (hcd : d * c = 1) :
    (scaleP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) d).comp (scaleP c) = AlgHom.id ℂ PR := by
  refine MvPolynomial.algHom_ext fun a => ?_
  rw [AlgHom.comp_apply, scaleP_X, map_mul, scaleP_X, AlgHom.id_apply]
  have e : scaleP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) d (C c) = C c := by simp [scaleP]
  rw [e, ← mul_assoc, ← C_mul, mul_comm c d, hcd, C_1, one_mul]

theorem scaleP_injective {c : ℂ} (hc : c ≠ 0) :
    Function.Injective (scaleP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c) := by
  intro f g h
  have e := scaleP_comp (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c c⁻¹ (inv_mul_cancel₀ hc)
  have h' := congrArg (scaleP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c⁻¹) h
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, e] at h'
  exact h'

theorem scaleP_inj' {c : ℂ} (hc : c ≠ 0) :
    Function.Injective ((algebraMap PR Fq).comp (scaleP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c).toRingHom) :=
  (IsFractionRing.injective PR Fq).comp (scaleP_injective hc)

/-- `P ↦ cP` on `ℂ(P)` -/
def thetaP (c : ℂ) (hc : c ≠ 0) : Fq →+* Fq := IsFractionRing.lift (scaleP_inj' (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) hc)

theorem thetaP_alg (c : ℂ) (hc : c ≠ 0) (f : PR) :
    thetaP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c hc (algebraMap PR Fq f) = algebraMap PR Fq (scaleP c f) :=
  IsFractionRing.lift_algebraMap _ _

theorem algC_eq (a : ℂ) : algebraMap ℂ Fq a = algebraMap PR Fq (C a) := rfl

theorem thetaP_const (c : ℂ) (hc : c ≠ 0) (a : ℂ) :
    thetaP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c hc (algebraMap ℂ Fq a) = algebraMap ℂ Fq a := by
  rw [algC_eq, thetaP_alg]
  congr 1
  exact (scaleP c).commutes a

theorem thetaP_pvec (c : ℂ) (hc : c ≠ 0) (a : ι) :
    thetaP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c hc (pvec a) = algebraMap ℂ Fq c * pvec a := by
  rw [pvec, thetaP_alg, scaleP_X, map_mul, algC_eq]

theorem substP_thetaP (c : ℂ) (hc : c ≠ 0) :
    SubstP (c • (1 : Matrix ι ι ℂ)) (thetaP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c hc) := by
  classical
  refine ⟨thetaP_const c hc, fun a => ?_⟩
  rw [thetaP_pvec]
  rw [Finset.sum_eq_single a]
  · simp [Matrix.smul_apply]
  · intro b _ hb
    simp [Matrix.smul_apply, hb]
  · intro h; exact absurd (Finset.mem_univ a) h

/-! ## the extension to `ℂ(P)(T)` -/

/-- coefficientwise map of Laurent polynomials -/
def mapL (f : Fq →+* Fq) : Lp →+* Lp := AddMonoidAlgebra.mapRingHom ℤ f

theorem mapL_C (f : Fq →+* Fq) (r : Fq) : mapL f (LaurentPolynomial.C r) = LaurentPolynomial.C (f r) := by
  show AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 _
  rw [AddMonoidAlgebra.mapRingHom_single]

theorem mapL_T (f : Fq →+* Fq) (n : ℤ) : mapL f (LaurentPolynomial.T n : Lp) = LaurentPolynomial.T n := by
  show AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single n 1) = AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

theorem mapL_injective (f : Fq →+* Fq) : Function.Injective (mapL f) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine LaurentPolynomial.ext fun n => ?_
  have h := congrArg (fun q : Lp => q.coeff n) hp
  simp only [mapL, AddMonoidAlgebra.coeff_mapRingHom] at h
  rw [AddMonoidAlgebra.coeff_zero] at h ⊢
  exact (map_eq_zero_iff _ f.injective).1 h

theorem mapL_inj' (f : Fq →+* Fq) : Function.Injective ((algebraMap Lp FTT).comp (mapL f)) :=
  (IsFractionRing.injective Lp FTT).comp (mapL_injective f)

/-- the extension of a ring endomorphism of `ℂ(P)` to `ℂ(P)(T)`, fixing `T` -/
def liftT (f : Fq →+* Fq) : FTT →+* FTT := IsFractionRing.lift (mapL_inj' f)

theorem liftT_alg (f : Fq →+* Fq) (g : Lp) : liftT f (algebraMap Lp FTT g) = algebraMap Lp FTT (mapL f g) :=
  IsFractionRing.lift_algebraMap _ _

/-- `P ↦ cP` on `ℂ(P)(T)` -/
def thetaT (c : ℂ) (hc : c ≠ 0) : FTT →+* FTT := liftT (thetaP c hc)

theorem thetaT_alg (c : ℂ) (hc : c ≠ 0) (g : Lp) :
    thetaT c hc (algebraMap Lp FTT g) = algebraMap Lp FTT (mapL (thetaP c hc) g) := liftT_alg _ g

theorem mapL_gLaurent (f : Fq →+* Fq) (hf : ∀ a : ℂ, f (algebraMap ℂ Fq a) = algebraMap ℂ Fq a)
    (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a' a : ι) : mapL f (gLaurent T Q a' a) = gLaurent T Q a' a := by
  simp only [gLaurent]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, mapL_C, mapL_T, hf]
  · rw [map_zero]

/-! ## the intertwining -/

section

variable (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)

theorem psiK_const (a : ℂ) :
    psiK QM Q hG (algebraMap ℂ Kz a) = algebraMap Lp FTT (LaurentPolynomial.C (algebraMap ℂ Fq a)) := by
  have e : algebraMap ℂ Kz a = algebraMap SZ Kz (C a) := rfl
  rw [e, psiK_alg]
  congr 1
  show (aeval _ : SZ →ₐ[ℂ] Lp) (C a) = _
  rw [aeval_C, LaurentPolynomial.algebraMap_apply]

/-- **intertwining**: `Θ_c ∘ ψ = ψ ∘ θ` for the scaling `θ` of `ℂ(z,x)` -/
theorem thetaT_psiK (c : ℂ) (hc : c ≠ 0) (θ : Kz →+* Kz) (hθ : ScalesX c θ) (f : Kz) :
    thetaT c hc (psiK QM Q hG f) = psiK QM Q hG (θ f) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have key : (thetaT c hc).comp (psiK QM Q hG) = (psiK QM Q hG).comp θ := by
    refine IsFractionRing.ringHom_ext (A := SZ) fun x => ?_
    have : ((thetaT c hc).comp (psiK QM Q hG)).comp (algebraMap SZ Kz) =
        ((psiK QM Q hG).comp θ).comp (algebraMap SZ Kz) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun o => ?_)
      · have e : algebraMap SZ Kz (C a) = algebraMap ℂ Kz a := rfl
        simp only [RingHom.comp_apply]
        rw [e, h1, psiK_const, thetaT_alg, mapL_C, thetaP_const]
      · simp only [RingHom.comp_apply]
        have e : algebraMap SZ Kz (X o) = genPt o := rfl
        rw [e]
        rcases o with _ | a
        · rw [h2, psiK_genPt, sigmaH_none, thetaT_alg, mapL_T]
        · rw [h3, map_mul, psiK_const, psiK_genPt, sigmaH_some, thetaT_alg, ← map_mul]
          congr 1
          simp only [gvec, map_sum, map_mul, mapL_C, thetaP_pvec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [mapL_gLaurent _ (thetaP_const c hc), mul_assoc]
    exact RingHom.congr_fun this x
  exact RingHom.congr_fun key f

end

theorem lC_injective : Function.Injective (LaurentPolynomial.C : Fq → Lp) := by
  intro a b h
  have := congrArg (fun q : Lp => q.coeff 0) h
  simpa using this

/-- **step 2, homogeneity** -/
theorem cpStep2h : CPStep2h := by
  intro m₁ m₂ m₃ QM Q _ hG c₀ b₀ n F hrel hhom c hc
  obtain ⟨θ, hθ, hc0⟩ := hhom c hc
  refine ⟨thetaP c hc, substP_thetaP c hc, ?_⟩
  unfold CPRel at hrel
  have hP : mapL (thetaP c hc) (∏ k ∈ Finset.range (Q / 4),
        (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ k)))) =
      ∏ k ∈ Finset.range (Q / 4),
        (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ k))) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub, mapL_T, mapL_C, thetaP_const]
  have hP0 : algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (∏ k ∈ Finset.range (Q / 4),
        (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ k)))) ^ b₀ ≠ 0 := by
    refine pow_ne_zero _ ?_
    intro h
    have h' := (IsFractionRing.injective (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)) (h.trans (map_zero _).symm)
    exact (Finset.prod_ne_zero_iff.2 fun k _ => QC.T_sub_C_ne_zero _) h'
  have h := congrArg (thetaT c hc) hrel
  rw [map_mul, map_mul, map_pow, map_pow, thetaT_alg, thetaT_alg, thetaT_alg, mapL_C, mapL_T, hP,
    thetaT_psiK QM Q hG c hc θ hθ, hc0, map_mul, psiK_const, mul_assoc, ← hrel, ← mul_assoc] at h
  have h2 := mul_right_cancel₀ hP0 h
  rw [← map_mul, ← map_mul] at h2
  exact lC_injective ((IsFractionRing.injective (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)) h2)

end Circle.QC2.CP

#print axioms Circle.QC2.CP.cpStep2h
