import P.QD.QD3Iter
import P.S45.Galois

/-!
# QD/QD3Gal — `QuarterTranslatesGalois` (the Galois half of the translates, `w3-norm.tex` l.101–106)

* `surj_of_integral`: an endomorphism of `K̄` over whose image every element of `ℂ(z,x)` is integral is surjective;
  so every lift `ι` of `z ↦ T^Q` is bijective (`lift_bijective`) and `T ↦ ζT` extends to an automorphism `σ̃` of `K̄`
  (`exists_sigmaTilde`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QD3

open QC QD QD2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kf" => Kzx m₁ m₂ m₃

/-- **surjectivity criterion** -/
theorem surj_of_integral (φ : 𝕂 →+* 𝕂) (h : ∀ k : Kf, IsIntegral φ.fieldRange (algebraMap Kf 𝕂 k)) :
    Function.Surjective φ := by
  classical
  haveI : IsAlgClosed φ.fieldRange := IsAlgClosed.of_ringEquiv 𝕂 _ φ.rangeRestrictFieldEquiv
  set A := Algebra.adjoin φ.fieldRange (Set.range (algebraMap Kf 𝕂))
  haveI : Algebra.IsIntegral φ.fieldRange A := Algebra.IsIntegral.adjoin (by rintro _ ⟨k, rfl⟩; exact h k)
  have hA : ∀ y : 𝕂, IsIntegral A y := by
    intro y
    have hy : IsIntegral Kf y := Algebra.IsIntegral.isIntegral y
    obtain ⟨p, hp, hpy⟩ := hy
    let g : Kf →+* A := (algebraMap Kf 𝕂).codRestrict A (fun k => Algebra.subset_adjoin ⟨k, rfl⟩)
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpy
  haveI : Algebra.IsIntegral φ.fieldRange 𝕂 := ⟨fun y => isIntegral_trans (A := A) y (hA y)⟩
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := φ.fieldRange) (K := 𝕂)
  intro y
  obtain ⟨l, rfl⟩ := hb.2 y
  obtain ⟨x, hx⟩ := l.2
  exact ⟨x, hx⟩

theorem isAlgebraic_of_mem {φ : 𝕂 →+* 𝕂} {y : 𝕂} (hy : y ∈ φ.fieldRange) : IsAlgebraic φ.fieldRange y :=
  isAlgebraic_algebraMap (⟨y, hy⟩ : φ.fieldRange)

/-- **every lift is bijective** -/
theorem lift_bijective {Q : ℕ} (hQ : 0 < Q) {ι : 𝕂 →+* 𝕂} (hι : IsSubstLift Q ι) : Function.Bijective ι := by
  refine ⟨ι.injective, surj_of_integral ι fun k => ?_⟩
  have hpoly : ∀ f : 𝒜, IsAlgebraic ι.fieldRange (polyBar f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      refine isAlgebraic_of_mem ⟨polyBar (MvPolynomial.C c), ?_⟩
      rw [hι]; simp [substTQ]
    | add f g hf hg => rw [show polyBar (f + g) = polyBar f + polyBar g by simp [polyBar]]; exact hf.add hg
    | mul_X f o hf =>
      rw [show polyBar (f * X o) = polyBar f * polyBar (X o) by simp [polyBar]]
      refine hf.mul ?_
      rcases o with _ | a
      · -- `T` is a root of `X^Q − T^Q`, and `T^Q = ι(z)`
        have hz : polyBar (X none : 𝒜) ^ Q ∈ ι.fieldRange :=
          ⟨polyBar (X none), by rw [hι]; simp [substTQ, polyBar]⟩
        refine ⟨Polynomial.X ^ Q - Polynomial.C ⟨_, hz⟩, Polynomial.X_pow_sub_C_ne_zero hQ _, ?_⟩
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        exact sub_self _
      · exact isAlgebraic_of_mem ⟨polyBar (X (some a)), by rw [hι]; simp [substTQ]⟩
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := 𝒜) k
  rw [map_div₀]
  have hg0 : algebraMap Kf 𝕂 (algebraMap 𝒜 Kf g) ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap Kf 𝕂).injective, map_ne_zero_iff _ (IsFractionRing.injective 𝒜 Kf)]
    exact nonZeroDivisors.ne_zero hg
  have : algebraMap Kf 𝕂 (algebraMap 𝒜 Kf f) / algebraMap Kf 𝕂 (algebraMap 𝒜 Kf g) = polyBar f * (polyBar g)⁻¹ := by
    rw [div_eq_mul_inv]; rfl
  rw [this]
  exact ((hpoly f).mul (hpoly g).inv).isIntegral

/-- `K̄` as a `ℂ(T,x)`-algebra through `T ↦ ζT` (not an instance) -/
def twAlgS (ζ : ℂ) (hζ : ζ ≠ 0) : Algebra Kf 𝕂 := ((algebraMap Kf 𝕂).comp (sigmaK ζ hζ)).toAlgebra

theorem sigmaK_inv_cancel {ζ : ℂ} (hζ : ζ ≠ 0) (k : Kf) :
    sigmaK ζ hζ (sigmaK ζ⁻¹ (inv_ne_zero hζ) k) = k := by
  rw [sigmaK_comp, sigmaK_congr (inv_mul_cancel₀ hζ) _ one_ne_zero, sigmaK_one]

/-- **`T ↦ ζT` extends to an automorphism of `K̄`** -/
theorem exists_sigmaTilde {ζ : ℂ} (hζ : ζ ≠ 0) :
    ∃ σt : 𝕂 ≃+* 𝕂, ∀ k : Kf, σt (algebraMap Kf 𝕂 k) = algebraMap Kf 𝕂 (sigmaK ζ hζ k) := by
  have htf : Module.IsTorsionFree Kf 𝕂 := inferInstance
  have halg : Algebra.IsAlgebraic Kf 𝕂 := inferInstance
  have htf' := (@Module.isTorsionFree_iff_algebraMap_injective Kf 𝕂 _ _ (twAlgS ζ hζ) _ _).2
    (RingHom.injective ((algebraMap Kf 𝕂).comp (sigmaK ζ hζ)))
  let φ := @IsAlgClosed.lift 𝕂 _ _ Kf _ _ 𝕂 _ _ _ (twAlgS ζ hζ) htf htf' halg
  let ψ : 𝕂 →+* 𝕂 := @AlgHom.toRingHom Kf 𝕂 𝕂 _ _ _ _ (twAlgS ζ hζ) φ
  have hφ : ∀ k : Kf, ψ (algebraMap Kf 𝕂 k) = algebraMap Kf 𝕂 (sigmaK ζ hζ k) :=
    fun k => @AlgHom.commutes Kf 𝕂 𝕂 _ _ _ _ (twAlgS ζ hζ) φ k
  have hsurj : Function.Surjective ψ := surj_of_integral ψ fun k => by
    refine (isAlgebraic_of_mem ⟨algebraMap Kf 𝕂 (sigmaK ζ⁻¹ (inv_ne_zero hζ) k), ?_⟩).isIntegral
    rw [hφ, sigmaK_inv_cancel]
  exact ⟨RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩, hφ⟩

theorem sigmaK_psiK {ζ : ℂ} (hζ : ζ ≠ 0) {Q : ℕ} (hQ : 0 < Q) (hζQ : ζ ^ Q = 1) (k : Kf) :
    sigmaK ζ hζ (psiK Q hQ k) = psiK Q hQ k := by
  have : (sigmaK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) ζ hζ).comp (psiK Q hQ) = psiK Q hQ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors 𝒜)
    ext f
    · simp only [RingHom.comp_apply, psiK_algebraMap, sigmaK_algebraMap, psi_eq_substTQ, rotA_substTQ hζQ]
    · simp only [RingHom.comp_apply, psiK_algebraMap, sigmaK_algebraMap, psi_eq_substTQ, rotA_substTQ hζQ]
  exact congrArg (fun φ => φ k) this

/-- `γ ↦ ι⁻¹ ρ ι` for an automorphism `ρ` fixing the image of `ψ` -/
def gammaOf (ιe : 𝕂 ≃+* 𝕂) (ρ : 𝕂 ≃+* 𝕂) (h : ∀ k : Kf, ιe.symm (ρ (ιe (algebraMap Kf 𝕂 k))) = algebraMap Kf 𝕂 k) :
    S45.Gal m₁ m₂ m₃ :=
  AlgEquiv.ofCommutes (ιe.trans (ρ.trans ιe.symm)) h

/-- the conjugation relation on `H` -/
def Crel {T : Trio m₁ m₂ m₃} (ED : EigenData T) (γ : 𝕂 →+* 𝕂) (t u : Fin ED.n) : Prop :=
  ∀ h ∈ Hgen T, γ (ED.lam t (toBar h)) = ED.lam u (toBar h)

theorem crel_unique {T : Trio m₁ m₂ m₃} {ED : EigenData T} {γ : 𝕂 →+* 𝕂} {t u u' : Fin ED.n}
    (h : Crel ED γ t u) (h' : Crel ED γ t u') : u = u' := by
  by_contra hne
  obtain ⟨h₀, hh₀, hne'⟩ := ED.distinct u u' hne
  exact hne' (by rw [← h h₀ hh₀, h' h₀ hh₀])

theorem crel_comp {T : Trio m₁ m₂ m₃} {ED : EigenData T} {γ γ' : 𝕂 →+* 𝕂} {t u w : Fin ED.n}
    (h : Crel ED γ t u) (h' : Crel ED γ' u w) : Crel ED (γ'.comp γ) t w := fun h₀ hh₀ => by
  rw [RingHom.comp_apply, h h₀ hh₀, h' h₀ hh₀]

theorem crel_exists {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T} {Δ : Finset (Fin ED.n)}
    (hΔ : IsQuarterActive QM S3 ED Δ) (γ : S45.Gal m₁ m₂ m₃) {t : Fin ED.n} (ht : t ∈ Δ) :
    ∃ u ∈ Δ, Crel ED (γ : 𝕂 →+* 𝕂) t u := by
  have hcl := S45.galClosed_active (quarterU_le_Hgen ED Δ) hΔ.2.2.2.1
  have hd : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s hs => by rw [hΔ.2.1 s hs]; exact one_ne_zero
  obtain ⟨z, hz, hz0⟩ := S45.exists_joint_vec ED t (hd t ht)
  obtain ⟨u, hu⟩ := S45.exists_conj (ED := ED) γ t hz hz0
  refine ⟨u, hcl γ t u ht hu, fun h hh => ?_⟩
  have := hu _ (S45.toBar_mem hh)
  simp only [S45.conjF, LinearMap.coe_mk, AddHom.coe_mk, S45.act_toBar] at this
  exact this

/-- **the transport identity** -/
theorem transport {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) {Q : ℕ} (hQ : 0 < Q)
    {ι : 𝕂 →+* 𝕂} (hι : IsSubstLift Q ι) (ρ γ : 𝕂 →+* 𝕂) (hργ : ∀ y, ρ (ι y) = ι (γ y))
    (hγ : ∀ k : Kf, γ (algebraMap Kf 𝕂 k) = algebraMap Kf 𝕂 k) {t u : Fin ED.n} (htu : Crel ED γ t u)
    {v : Idx m₁ m₂ m₃ → Kf} (hv : v ∈ quarterUQ ED Δ Q) :
    ρ (lamT ED ι t (toBar v)) = lamT ED ι u (fun a => ρ (toBar v a)) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    have hb : toBar (fun a => algebraMap 𝒜 Kf (substTQ Q (Y a))) = fun a => polyBar (psi Q (Y a)) := rfl
    have hfix : ∀ a, ρ (polyBar (psi Q (Y a))) = polyBar (psi Q (Y a)) := fun a => by
      rw [psi_eq_substTQ, ← hι, hργ]; congr 1; exact hγ _
    rw [hb, lamT_psi ED hι, hργ, htu _ (quarterU_le_Hgen ED Δ hY)]
    simp only [hfix]
    rw [lamT_psi ED hι]
  | zero =>
    have h0 : toBar (0 : Idx m₁ m₂ m₃ → Kf) = 0 := by funext a; simp [toBar]
    rw [h0]; simp [lamT]
  | add x y _ _ hx hy =>
    have : toBar (x + y) = toBar x + toBar y := by funext a; simp [toBar]
    rw [this, lamT_add, map_add, hx, hy, ← lamT_add]
    congr 1; funext a; simp
  | smul k x _ hx =>
    have : toBar (k • x) = algebraMap Kf 𝕂 k • toBar x := by funext a; simp [toBar]
    rw [this, lamT_smul, map_mul, hx]
    have : (fun a => ρ ((algebraMap Kf 𝕂 k • toBar x) a)) = ρ (algebraMap Kf 𝕂 k) • fun a => ρ (toBar x a) := by
      funext a; simp
    rw [this, lamT_smul]

/-- iterates of a ring automorphism -/
def iterRE (e : 𝕂 ≃+* 𝕂) : ℕ → (𝕂 ≃+* 𝕂)
  | 0 => RingEquiv.refl _
  | j + 1 => (iterRE e j).trans e

/-- **`QuarterTranslatesGalois` (proved)** -/
theorem quarterTranslatesGalois : QuarterTranslatesGalois := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ Q _ v hv ι hι hex s hs
  classical
  obtain ⟨μ, hμ, hμv⟩ := hex
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hζ0 := zeta_ne_zero' Q
  have hζQ : zeta Q ^ Q = 1 := (isPrimitiveRoot_zeta Q).pow_eq_one
  obtain ⟨σt, hσt⟩ := exists_sigmaTilde (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) hζ0
  set ιe : Kbar m₁ m₂ m₃ ≃+* Kbar m₁ m₂ m₃ := RingEquiv.ofBijective ι (lift_bijective hQ hι)
  have hιk : ∀ k : Kzx m₁ m₂ m₃, ιe (algebraMap _ _ k) = algebraMap _ _ (psiK Q hQ k) :=
    fun k => subst_lift_algebraMap hQ hι k
  have hιks : ∀ k : Kzx m₁ m₂ m₃, ιe.symm (algebraMap _ _ (psiK Q hQ k)) = algebraMap _ _ k := fun k => by
    rw [RingEquiv.symm_apply_eq, hιk]
  set σp : ℕ → (Kbar m₁ m₂ m₃ ≃+* Kbar m₁ m₂ m₃) := iterRE σt
  have hσp : ∀ j (k : Kzx m₁ m₂ m₃), σp j (algebraMap _ _ k) =
      algebraMap _ _ (sigmaK (zeta Q ^ j) (zeta_pow_ne_zero Q j) k) := by
    intro j
    induction j with
    | zero => intro k; simp only [σp, iterRE, RingEquiv.refl_apply]; rw [sigmaK_congr (pow_zero _) _ one_ne_zero,
        sigmaK_one]
    | succ j ih =>
      intro k
      simp only [σp, iterRE, RingEquiv.trans_apply] at ih ⊢
      rw [ih, hσt, sigmaK_comp, sigmaK_congr (show zeta Q ^ j * zeta Q = zeta Q ^ (j + 1) by rw [pow_succ])]
  have hfixσ : ∀ j (k : Kzx m₁ m₂ m₃), σp j (algebraMap _ _ (psiK Q hQ k)) = algebraMap _ _ (psiK Q hQ k) :=
    fun j k => by rw [hσp, sigmaK_psiK _ hQ (zeta_pow_pow_Q Q j)]
  have hg : ∀ ρ : Kbar m₁ m₂ m₃ ≃+* Kbar m₁ m₂ m₃,
      (∀ k : Kzx m₁ m₂ m₃, ρ (algebraMap _ _ (psiK Q hQ k)) = algebraMap _ _ (psiK Q hQ k)) →
      ∀ k : Kzx m₁ m₂ m₃, ιe.symm (ρ (ιe (algebraMap _ _ k))) = algebraMap _ _ k := fun ρ hρ k => by
    rw [hιk, hρ, hιks]
  have hργ : ∀ (ρ : Kbar m₁ m₂ m₃ ≃+* Kbar m₁ m₂ m₃) (hρ : ∀ k, ρ (algebraMap _ _ (psiK Q hQ k)) =
      algebraMap _ _ (psiK Q hQ k)) (y : Kbar m₁ m₂ m₃), ρ (ι y) = ι (gammaOf ιe ρ (hg ρ hρ) y) := by
    intro ρ hρ y
    show ρ (ι y) = ιe (ιe.symm (ρ (ιe y)))
    rw [RingEquiv.apply_symm_apply]; rfl
  have hγK : ∀ (ρ : Kbar m₁ m₂ m₃ ≃+* Kbar m₁ m₂ m₃) (hρ : ∀ k, ρ (algebraMap _ _ (psiK Q hQ k)) =
      algebraMap _ _ (psiK Q hQ k)) (k : Kzx m₁ m₂ m₃),
      gammaOf ιe ρ (hg ρ hρ) (algebraMap _ _ k) = algebraMap _ _ k := fun ρ hρ k => AlgEquiv.commutes _ k
  have hγapp : ∀ (ρ : Kbar m₁ m₂ m₃ ≃+* Kbar m₁ m₂ m₃) hρ y, gammaOf ιe ρ (hg ρ hρ) y = ιe.symm (ρ (ιe y)) :=
    fun _ _ _ => rfl
  -- the orbit element and the decomposition `ρ₀ = σ̃^k ν`
  obtain ⟨σ0, hσ0⟩ := hΔ.1.2 μ hμ s hs
  have hC0 : Crel ED (σ0 : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) μ s := fun h hh => (hσ0 h hh).symm
  set ρ0 : Kbar m₁ m₂ m₃ ≃+* Kbar m₁ m₂ m₃ := ιe.symm.trans (σ0.toRingEquiv.trans ιe)
  have hρ0 : ∀ y, ρ0 y = ιe (σ0 (ιe.symm y)) := fun _ => rfl
  have hρ0fix : ∀ k : Kzx m₁ m₂ m₃, ρ0 (algebraMap _ _ (psiK Q hQ k)) = algebraMap _ _ (psiK Q hQ k) := by
    intro k; rw [hρ0, hιks, AlgEquiv.commutes, hιk]
  set Tb : Kbar m₁ m₂ m₃ := algebraMap _ _ (Trio.varT : Kzx m₁ m₂ m₃)
  have hTQ : Tb ^ Q = algebraMap _ _ (psiK Q hQ (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (X none))) := by
    rw [psiK_algebraMap, psi, aeval_X]; simp only [Option.elim]; rw [map_pow, map_pow]; rfl
  have hρT : (ρ0 Tb) ^ Q = Tb ^ Q := by rw [← map_pow, hTQ, hρ0fix]
  obtain ⟨k, hkQ, hk⟩ : ∃ k < Q, ρ0 Tb = algebraMap ℂ _ (zeta Q ^ k) * Tb := by
    have hprim : IsPrimitiveRoot (algebraMap ℂ (Kbar m₁ m₂ m₃) (zeta Q)) Q :=
      (isPrimitiveRoot_zeta Q).map_of_injective (algebraMap ℂ (Kbar m₁ m₂ m₃)).injective
    have hX := X_pow_sub_C_eq_prod hprim hQ (rfl : Tb ^ Q = Tb ^ Q)
    have h0 := congrArg (Polynomial.eval (ρ0 Tb)) hX
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hρT, sub_self,
      Polynomial.eval_prod] at h0
    obtain ⟨i, hi, hi0⟩ := Finset.prod_eq_zero_iff.1 h0.symm
    refine ⟨i, Finset.mem_range.1 hi, ?_⟩
    rw [sub_eq_zero] at hi0
    rw [hi0, map_pow]
  set ν : Kbar m₁ m₂ m₃ ≃+* Kbar m₁ m₂ m₃ := ρ0.trans (σp k).symm
  have hσpT : σp k Tb = algebraMap ℂ _ (zeta Q ^ k) * Tb := by
    rw [hσp, sigmaK_varT, map_mul, ← IsScalarTower.algebraMap_apply]
  have hνK : ∀ k' : Kzx m₁ m₂ m₃, ν (algebraMap _ _ k') = algebraMap _ _ k' := by
    have hfix : (ν : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃).comp (algebraMap (Kzx m₁ m₂ m₃) _) =
        algebraMap (Kzx m₁ m₂ m₃) _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ))
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.coe_coe]
        show (σp k).symm (ρ0 _) = _
        rw [RingEquiv.symm_apply_eq]
        have e1 : algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (C c)) =
            algebraMap _ _ (psiK Q hQ (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (C c))) := by
          rw [psiK_algebraMap, psi, aeval_C]; rfl
        rw [e1, hρ0fix, hfixσ]
      · rintro (_ | a)
        · simp only [RingHom.comp_apply, RingHom.coe_coe]
          show (σp k).symm (ρ0 Tb) = Tb
          rw [RingEquiv.symm_apply_eq, hk, hσpT]
        · simp only [RingHom.comp_apply, RingHom.coe_coe]
          show (σp k).symm (ρ0 _) = _
          rw [RingEquiv.symm_apply_eq]
          have e1 : algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (X (some a))) =
              algebraMap _ _ (psiK Q hQ (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (X (some a)))) := by
            rw [psiK_algebraMap, psi, aeval_X]; rfl
          rw [e1, hρ0fix, hfixσ]
    exact fun k' => congrArg (fun φ => φ k') hfix
  have hνfix : ∀ k' : Kzx m₁ m₂ m₃, ν (algebraMap _ _ (psiK Q hQ k')) = algebraMap _ _ (psiK Q hQ k') :=
    fun k' => hνK _
  -- `μ' = ν μ` is seen by `v`
  obtain ⟨μ', hμ'Δ, hμ'⟩ := crel_exists hΔ (gammaOf ιe ν (hg ν hνfix)) hμ
  have hμ'v : lamT ED ι μ' (toBar v) ≠ 0 := by
    have h1 := transport ED Δ hQ hι ν (gammaOf ιe ν (hg ν hνfix)) (hργ ν hνfix) (hγK ν hνfix) hμ' hv
    have hνv : (fun a => (ν : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (toBar v a)) = toBar v :=
      funext fun a => hνK (v a)
    rw [hνv] at h1
    rw [← h1]
    exact (map_ne_zero (ν : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃)).2 hμv
  -- the index sequence of the translates
  have hfixσt : ∀ k' : Kzx m₁ m₂ m₃, σt (algebraMap _ _ (psiK Q hQ k')) = algebraMap _ _ (psiK Q hQ k') :=
    fun k' => by rw [hσt, sigmaK_psiK _ hQ hζQ]
  set γ1 := gammaOf ιe σt (hg σt hfixσt)
  have hnext : ∀ t ∈ Δ, ∃ u ∈ Δ, Crel ED (γ1 : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) t u := fun t ht => crel_exists hΔ γ1 ht
  set nxt : Fin ED.n → Fin ED.n := fun t => if h : t ∈ Δ then Classical.choose (hnext t h) else t
  have hnxt : ∀ t ∈ Δ, nxt t ∈ Δ ∧ Crel ED (γ1 : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) t (nxt t) := fun t ht => by
    simp only [nxt, dif_pos ht]; exact Classical.choose_spec (hnext t ht)
  set u : ℕ → Fin ED.n := fun i => nxt^[i] μ'
  have hu : ∀ i, u i ∈ Δ ∧ Crel ED (gammaOf ιe (σp i) (hg _ (hfixσ i)) : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) μ' (u i) := by
    intro i
    induction i with
    | zero =>
      refine ⟨hμ'Δ, fun h hh => ?_⟩
      show ιe.symm (σp 0 (ιe _)) = _
      simp only [σp, iterRE, RingEquiv.refl_apply, RingEquiv.symm_apply_apply]; rfl
    | succ i ih =>
      have hn := hnxt (u i) ih.1
      refine ⟨by simpa [u, Function.iterate_succ_apply'] using hn.1, fun h hh => ?_⟩
      have := crel_comp ih.2 hn.2 h hh
      rw [show u (i + 1) = nxt (u i) by simp [u, Function.iterate_succ_apply']]
      rw [← this]
      show ιe.symm (σt (σp i (ιe _))) = ιe.symm (σt (ιe (ιe.symm (σp i (ιe _)))))
      rw [RingEquiv.apply_symm_apply]
  -- `u k = s`
  have huk : u k = s := by
    have hcomp := crel_comp hμ' (hu k).2
    refine crel_unique (fun h hh => ?_) hC0
    rw [← hcomp h hh]
    show σ0 _ = ιe.symm (σp k (ιe (ιe.symm ((σp k).symm (ρ0 (ιe _))))))
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hρ0, RingEquiv.symm_apply_apply,
      RingEquiv.symm_apply_apply]
  -- pigeonhole and periodicity
  obtain ⟨a, ha, b, hb, hab, habe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (Δ.card + 1)) (t := Δ) (by simp) (fun i _ => (hu i).1)
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha (Ne.symm hab) habe.symm (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hab))
  have hper : ∀ i, a ≤ i → u (i + (b - a)) = u i := by
    intro i hi
    have e1 : i + (b - a) = (i - a) + b := by omega
    have e2 : i = (i - a) + a := by omega
    simp only [u] at habe ⊢
    rw [e1, Function.iterate_add_apply, ← habe, ← Function.iterate_add_apply, ← e2]
  have hred : ∀ n, ∃ j < b, u j = u n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < b
      · exact ⟨n, hn, rfl⟩
      · obtain ⟨j, hj, hj'⟩ := ih (n - (b - a)) (by omega)
        refine ⟨j, hj, hj'.trans ?_⟩
        have := hper (n - (b - a)) (by omega)
        rw [show n - (b - a) + (b - a) = n by omega] at this
        exact this.symm
  obtain ⟨j, hjb, hj⟩ := hred k
  have hbΔ : b ≤ Δ.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  refine ⟨j, by omega, ?_⟩
  have h1 := transport ED Δ hQ hι (σp j) (gammaOf ιe (σp j) (hg _ (hfixσ j))) (hργ _ (hfixσ j))
    (hγK _ (hfixσ j)) (hu j).2 hv
  rw [hj, huk] at h1
  have hvj : (fun a => (σp j : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (toBar v a)) =
      toBar fun a => sigmaK (zeta Q ^ j) (zeta_pow_ne_zero Q j) (v a) := funext fun a => hσp j (v a)
  rw [hvj] at h1
  rw [← h1]
  exact (map_ne_zero (σp j : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃)).2 hμ'v

end Circle.QD3
