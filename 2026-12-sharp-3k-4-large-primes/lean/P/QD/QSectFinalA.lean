import P.QD.QSectFinal1
import P.QD.QSectFinal3
import P.QD.QSectBridge
import P.QD.QSectCount

/-!
# QD/QSectFinalA — helper lemmas of the assembly (equations between the two models)
-/

open MvPolynomial Circle Circle.QC S3

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace Circle.QSect

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "FTT" => FT m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- a polynomial equation holding on `U` holds on the substituted `U` -/
theorem eq_of_mem_substSpan (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (U : Submodule Kz (Idx m₁ m₂ m₃ → Kz)) (m : Idx m₁ m₂ m₃ → SZ)
    (hm : ∀ h ∈ U, ∑ a, algebraMap SZ Kz (m a) * h a = 0) {y : Idx m₁ m₂ m₃ → FTT}
    (hy : y ∈ QC2.substSpan (QC2.psiK QM Q hG) U) :
    ∑ a, algebraMap Lp FTT (QC.sigmaH QM.T Q (m a)) * y a = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, hh, rfl⟩ := hx
    have := congrArg (QC2.psiK QM Q hG) (hm h hh)
    rw [map_sum, map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, QC2.psiK_alg]; rfl
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    have e : ∑ a, algebraMap Lp FTT (QC.sigmaH QM.T Q (m a)) * (c • x) a =
        c * ∑ a, algebraMap Lp FTT (QC.sigmaH QM.T Q (m a)) * x a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, hx, mul_zero]

/-- an equation transfers between `K_T` and `ℂ(p)[T,T⁻¹]` along `θ` -/
theorem eq_transfer (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (θ : Trio.KT m₁ m₂ m₃ →+* FTT)
    (hθ : ∀ f : SZ, θ (algebraMap SZ (Trio.KT m₁ m₂ m₃) (substTQ Q f)) = algebraMap Lp FTT (QC.sigmaH QM.T Q f))
    (v : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃) (y : Idx m₁ m₂ m₃ → Lp) (hvy : ∀ a, θ (v a) = algebraMap Lp FTT (y a))
    (m : Idx m₁ m₂ m₃ → SZ) :
    (∑ a, algebraMap SZ (Trio.KT m₁ m₂ m₃) (substTQ Q (m a)) * v a = 0) ↔
      (∑ a, QC.sigmaH QM.T Q (m a) * y a = 0) := by
  have e : θ (∑ a, algebraMap SZ (Trio.KT m₁ m₂ m₃) (substTQ Q (m a)) * v a) =
      algebraMap Lp FTT (∑ a, QC.sigmaH QM.T Q (m a) * y a) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, map_mul, hθ, hvy]
  constructor
  · intro h
    rw [h, map_zero] at e
    exact (IsFractionRing.injective Lp FTT) (e.symm.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero] at e
    exact θ.injective (e.trans (map_zero _).symm)

/-- a vector of `K_T^D` satisfying the substituted equations of `U` lies in `𝒰_Q` -/
theorem mem_quarterUQ_of_eqs (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (θ : Trio.KT m₁ m₂ m₃ →+* FTT)
    (hθ : ∀ f : SZ, θ (algebraMap SZ (Trio.KT m₁ m₂ m₃) (substTQ Q f)) = algebraMap Lp FTT (QC.sigmaH QM.T Q f))
    {ED : EigenData QM.T} (Δ : Finset (Fin ED.n)) (t : ℕ) (n : Fin t → Idx m₁ m₂ m₃ → SZ)
    (hn : ∀ h : Idx m₁ m₂ m₃ → Kz, (∀ i, ∑ a, algebraMap SZ Kz (n i a) * h a = 0) → h ∈ quarterU ED Δ)
    (v : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃)
    (hv : ∀ i, ∑ a, algebraMap SZ (Trio.KT m₁ m₂ m₃) (substTQ Q (n i a)) * v a = 0) :
    v ∈ quarterUQ ED Δ Q := by
  classical
  let sT : SZ →+* SZ := (MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ =>
    Option.elim o (MvPolynomial.X none ^ Q) (fun a => MvPolynomial.X (some a))) : SZ →ₐ[ℂ] SZ).toRingHom
  have hsT : ∀ f, sT f = substTQ Q f := fun f => rfl
  have hinj : Function.Injective ((algebraMap SZ (Trio.KT m₁ m₂ m₃)).comp sT) := by
    intro f g hfg
    have h1 := congrArg θ hfg
    simp only [RingHom.comp_apply, hsT, hθ] at h1
    exact QC.psiH_injective QM Q hG h1
  let ψT : Kz →+* Trio.KT m₁ m₂ m₃ := IsFractionRing.lift hinj
  have hψ : ∀ f : SZ, ψT (algebraMap SZ Kz f) = algebraMap SZ (Trio.KT m₁ m₂ m₃) (substTQ Q f) :=
    fun f => IsFractionRing.lift_algebraMap hinj f
  have hk := kerBaseChange Kz (Trio.KT m₁ m₂ m₃) ψT (Idx m₁ m₂ m₃) t (fun i a => algebraMap SZ Kz (n i a)) v
    (fun i => by simpa only [hψ] using hv i)
  refine (Submodule.span_le.2 ?_) hk
  rintro _ ⟨h, hh, rfl⟩
  have hhU := hn h hh
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors SZ) (fun a : Idx m₁ m₂ m₃ => h a)
  choose Y hY using hb
  have hb0 : algebraMap SZ Kz (b : SZ) ≠ 0 := by
    have := nonZeroDivisors.ne_zero b.2
    exact fun h0 => this ((IsFractionRing.injective SZ Kz) (h0.trans (map_zero _).symm))
  have hYa : ∀ a, algebraMap SZ Kz (Y a) = algebraMap SZ Kz (b : SZ) * h a := by
    intro a; rw [hY a]; simp [Algebra.smul_def]
  have hYU : (fun a => algebraMap SZ Kz (Y a)) = algebraMap SZ Kz (b : SZ) • h := by
    funext a; rw [hYa a]; rfl
  have hmem : (fun a => algebraMap SZ Kz (Y a)) ∈ quarterU ED Δ := by
    rw [hYU]; exact Submodule.smul_mem _ _ hhU
  have hψb : ψT (algebraMap SZ Kz (b : SZ)) ≠ 0 :=
    fun h0 => hb0 (ψT.injective (h0.trans (map_zero _).symm))
  have e : (fun a => ψT (h a)) = (ψT (algebraMap SZ Kz (b : SZ)))⁻¹ •
      (fun a => algebraMap SZ (Trio.KT m₁ m₂ m₃) (substTQ Q (Y a))) := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul, ← hψ, hYa a, map_mul, ← mul_assoc, inv_mul_cancel₀ hψb, one_mul]
  show (fun a => ψT (h a)) ∈ quarterUQ ED Δ Q
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Y, hmem, rfl⟩)

end Circle.QSect
