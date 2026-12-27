import P.S45.QPoleII
import P.S45.QBlocksC
import P.QD.QSectFinal2
import P.QD.QSectChart
import P.QC.QSMain
import P.QC.QSLaur
import P.QC.QIntChart
import P.S45.TangentB

/-!
# S45/QNoPole — `QNoPoleSumsK` by the trace route (argument)

For the section's Laurent vector `y` (`y_a = Σ_u c_{a,u}(p) T^u`, `ψ(y) := ι ∘ y ∈ (𝒰)_T` through the transfer map):
1. the trace `Λ(v) = Σ_a ψ(L_a) v_a / ψ(f₀)` (`L = Lvec f₀`, QSect.trace_Kz: on `𝒰`, `Σ_{s∈Δ} λ_s = L·h/f₀`) splits
   `v − (2Λ(v)/N)·ψ(x) ∈ (traceZero ED univ)_T` for `v ∈ (𝒰)_T` (`decomp_mem`), `N = Σ_s 2 d_s`;
2. at a datum over `ζ^r`, `ι(Λ ψ(y)) = Σ_{s∈Δ} ψb(λ_s(κ ∘ Y))` (`lamSum_eq`), so the hypothesis gives `w(ι τ) ≤ 1`
   and `τ = Λ ψ(y) = a_r / b_r` with `b_r(ζ^r) ≠ 0` (`tau_regular`; a datum over each `ζ^r`: `exists_datumC`);
3. `QSums.sums_vanish` on `traceZero ED univ` (`QSect.sums_traceZero`) for `y₁ = N b_r y − 2 a_r G(T)ᵗp`;
4. the list sums of `G(T)ᵗp` vanish on `𝒮` (`QInt.Chart.rows_vanish`); hence the list sums of `y` do.
**`qNoPoleSumsK : QNoPoleSumsK`**.
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

/-! ## a datum over each point, closed grid -/

/-- `Sep.exists_datum` for the closed grid (same proof) -/
theorem exists_datumC (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (hinj : Function.Injective (substA T Q clC)) (n : ℕ) :
    ∃ (Ω : Type) (_ : Field Ω) (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
      (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (w : Valuation Ω Γ),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clC f)) ∧
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) ∧ w (ι (TF - cC (zeta Q ^ n))) < 1 := by
  let Ω := AlgebraicClosure (FTA m₁ m₂ m₃)
  let ι : FTA m₁ m₂ m₃ →+* Ω := algebraMap _ _
  let φK : Kzx m₁ m₂ m₃ →+* FTA m₁ m₂ m₃ := IsFractionRing.lift hinj
  letI : Algebra (Kzx m₁ m₂ m₃) Ω := (ι.comp φK).toAlgebra
  let ψa : Kbar m₁ m₂ m₃ →ₐ[Kzx m₁ m₂ m₃] Ω := IsAlgClosed.lift
  have hφ : Function.Injective (phiP ι) :=
    ι.injective.comp ((IsFractionRing.injective (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)).comp
      Polynomial.toLaurent_injective)
  obtain ⟨B, hB1, hB2⟩ := exists_valuationSubring_at (phiP ι) hφ
    (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n))
  refine ⟨Ω, inferInstance, ι, ψa.toRingHom, B.ValueGroup, inferInstance, B.valuation, fun f => ?_,
    fun x hx => ?_, ?_⟩
  · show ψa (algebraMap (Kzx m₁ m₂ m₃) _ (algebraMap _ _ f)) = _
    rw [ψa.commutes]
    show ι (φK (algebraMap _ _ f)) = _
    rw [IsFractionRing.lift_algebraMap]
  · rw [← phiP_C]; exact hB1 x hx
  · rw [← phiP_sub]; exact hB2

/-- a datum compatible with a root embedding (closed grid) is compatible with `QC2.psiK` on `ℂ(z, x)`
(`compat_psiK`, copied) -/
theorem compat_psiKC (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    {κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃} (hκ : IsRootEmb Q κ) {Ω : Type} [Field Ω]
    {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : Kbar m₁ m₂ m₃ →+* Ω} (hc : CompatTcl QM.T Q clC κ ι ψb) :
    ∀ y : Kzx m₁ m₂ m₃, ψb (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) y) = ι (QC2.psiK QM Q hG y) := by
  have hsub : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      substA QM.T Q clC f = algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃) (QC.sigmaH QM.T Q f) := by
    have : substA QM.T Q clC =
        (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)).comp (QC.sigmaH QM.T Q) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
      · simp [substA, QC.sigmaH, cC, cF]
      · rcases o with _ | a
        · simp only [substA, QC.sigmaH, TF, eval₂Hom_X', Option.elim, RingHom.coe_comp, Function.comp_apply,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
          rw [← map_pow, LaurentPolynomial.T_pow, mul_one]
        · simp only [substA, QC.sigmaH, eval₂Hom_X', Option.elim, RingHom.coe_comp, Function.comp_apply,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_sum, map_mul, xA, pF, GA, cF]
          rfl
    intro f; exact congrArg (fun φ => φ f) this
  have h : ψb.comp (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) = ι.comp (QC2.psiK QM Q hG) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) ?_
    refine RingHom.ext fun f => ?_
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [← hκ, S3.IK.psiQ_algebraMap, hc, substT_substTQC, hsub, QC2.psiK_alg]
  intro y
  exact congrArg (fun φ : Kzx m₁ m₂ m₃ →+* Ω => φ y) h

/-! ## the trace on `𝒰` -/

/-- `N = Σ_s 2 d_s` -/
def NN {T : Trio m₁ m₂ m₃} (ED : EigenData T) : ℕ := ∑ s, 2 * ED.d s

/-- the generic point `x` -/
def xK : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun a => genPt (some a)

section trace

variable (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (Q : ℕ) [NeZero Q]
  (hG : ∀ l, QC.ListGrid QM Q l)

/-- the trace functional on substituted vectors: `Λ(v) = Σ_a ψ(L_a) v_a / ψ(f₀)` -/
def LamT (v : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) : FT m₁ m₂ m₃ :=
  (∑ a, QC2.psiK QM Q hG (algebraMap _ (Kzx m₁ m₂ m₃) (QSect.Lvec (S3.f 0) a)) * v a) /
    QC2.psiK QM Q hG (algebraMap _ (Kzx m₁ m₂ m₃) (S3.f 0))

theorem LamT_add (v v' : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) :
    LamT QM S3 Q hG (v + v') = LamT QM S3 Q hG v + LamT QM S3 Q hG v' := by
  simp only [LamT, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

theorem LamT_smul (r : FT m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) :
    LamT QM S3 Q hG (r • v) = r * LamT QM S3 Q hG v := by
  simp only [LamT, Pi.smul_apply, smul_eq_mul]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

theorem f0_ne : algebraMap _ (Kzx m₁ m₂ m₃) (S3.f 0) ≠ 0 := fun h0 =>
  (S3.hf 0).2.1.ne_zero ((IsFractionRing.injective _ (Kzx m₁ m₂ m₃)) (h0.trans (map_zero _).symm))

/-- `trBar` on `𝒰` is `2 L·h/f₀` -/
theorem trBar_quarterU {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ) {h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃}
    (hh : h ∈ quarterU ED Δ) :
    QSect.trBar ED (toBar h) = algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)
      (2 * ((∑ a, algebraMap _ (Kzx m₁ m₂ m₃) (QSect.Lvec (S3.f 0) a) * h a) / algebraMap _ _ (S3.f 0))) := by
  classical
  have h1 := QSect.trace_Kz hΔ hh
  have hf : polyBar (S3.f 0) ≠ 0 := fun h0 =>
    f0_ne QM S3 ((algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective (h0.trans (map_zero _).symm))
  rw [QSect.trBar, ← Finset.sum_subset (Finset.subset_univ Δ) (fun s _ hs => by
    rw [QSect.inactive_zero ED Δ hh s hs, mul_zero])]
  have : ∀ s ∈ Δ, ((2 * ED.d s : ℕ) : Kbar m₁ m₂ m₃) * ED.lam s (toBar h) = 2 * ED.lam s (toBar h) := by
    intro s hs; rw [hΔ.2.1 s hs]; norm_num
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, map_mul, map_div₀, map_ofNat, h1]
  show _ = 2 * (polyBar (S3.f 0) * _ / polyBar (S3.f 0))
  rw [mul_div_cancel_left₀ _ hf]

theorem trBar_x : QSect.trBar ED (toBar (xK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))) = (NN ED : Kbar m₁ m₂ m₃) := by
  rw [QSect.trBar, NN, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := ED.at_x s
  rw [show (xK : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) = fun v => genPt (some v) from rfl, this, mul_one]

theorem NN_pos {i₀ : Fin ED.n} (hd : ∀ s, 1 ≤ ED.d s) : 0 < NN ED :=
  Finset.sum_pos' (fun s _ => Nat.zero_le _) ⟨i₀, Finset.mem_univ _, Nat.mul_pos two_pos (hd i₀)⟩

theorem trBar_sub (h h' : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (r : Kzx m₁ m₂ m₃) :
    QSect.trBar ED (toBar (h - r • h')) =
      QSect.trBar ED (toBar h) - algebraMap _ (Kbar m₁ m₂ m₃) r * QSect.trBar ED (toBar h') := by
  have e : toBar (h - r • h') = toBar h - algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) r • toBar h' := by
    funext a; simp [toBar, Algebra.smul_def]
  rw [e, QSect.trBar, QSect.trBar, QSect.trBar, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_sub, map_smul, smul_eq_mul]; ring

/-- **step 1**: `v − (2Λ(v)/N)·ψ(x) ∈ (traceZero ED univ)_T` for `v ∈ (𝒰)_T` -/
theorem decomp_mem {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ) (hN : 0 < NN ED)
    {v : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃} (hv : v ∈ QC2.substSpan (QC2.psiK QM Q hG) (quarterU ED Δ)) :
    v - (2 * LamT QM S3 Q hG v / (NN ED : FT m₁ m₂ m₃)) • (fun a => QC2.psiK QM Q hG (xK a)) ∈
      QC2.substSpan (QC2.psiK QM Q hG) (QSect.traceZero ED Finset.univ) := by
  classical
  set ψ := QC2.psiK QM Q hG with hψ
  have hNK : ((NN ED : ℕ) : Kzx m₁ m₂ m₃) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, hh, rfl⟩ := hx
    set t : Kzx m₁ m₂ m₃ := (∑ a, algebraMap _ (Kzx m₁ m₂ m₃) (QSect.Lvec (S3.f 0) a) * h a) /
      algebraMap _ _ (S3.f 0) with ht
    have hmem : h - (2 * t / (NN ED : Kzx m₁ m₂ m₃)) • xK ∈ QSect.traceZero ED Finset.univ := by
      refine ⟨(Hgen QM.T).sub_mem (QC2.quarterU_le ED Δ hh) ((Hgen QM.T).smul_mem _ (x_mem_Hgen' QM.T)),
        fun s hs => absurd (Finset.mem_univ s) hs, ?_⟩
      rw [trBar_sub, trBar_quarterU QM S3 ED hΔ hh, trBar_x, ← ht, map_div₀, map_natCast]
      have hNb : ((NN ED : ℕ) : Kbar m₁ m₂ m₃) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      field_simp
      ring
    have hLt : LamT QM S3 Q hG (QC2.vmap ψ h) = ψ t := by
      rw [LamT, ht, map_div₀, map_sum]
      simp only [map_mul]
      rfl
    have e : QC2.vmap ψ h - (2 * LamT QM S3 Q hG (QC2.vmap ψ h) / (NN ED : FT m₁ m₂ m₃)) •
        (fun a => ψ (xK a)) = QC2.vmap ψ (h - (2 * t / (NN ED : Kzx m₁ m₂ m₃)) • xK) := by
      rw [hLt]
      funext a
      simp only [QC2.vmap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_div₀, map_natCast,
        map_ofNat]
    rw [e]
    exact Submodule.subset_span ⟨_, hmem, rfl⟩
  | zero =>
    have : (0 : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) - (2 * LamT QM S3 Q hG 0 / (NN ED : FT m₁ m₂ m₃)) •
        (fun a => ψ (xK a)) = 0 := by
      have h0 : LamT QM S3 Q hG 0 = 0 := by simp [LamT]
      rw [h0]; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (x + y) - (2 * LamT QM S3 Q hG (x + y) / (NN ED : FT m₁ m₂ m₃)) • (fun a => ψ (xK a)) =
        (x - (2 * LamT QM S3 Q hG x / (NN ED : FT m₁ m₂ m₃)) • (fun a => ψ (xK a))) +
        (y - (2 * LamT QM S3 Q hG y / (NN ED : FT m₁ m₂ m₃)) • (fun a => ψ (xK a))) := by
      rw [LamT_add]; funext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : r • x - (2 * LamT QM S3 Q hG (r • x) / (NN ED : FT m₁ m₂ m₃)) • (fun a => ψ (xK a)) =
        r • (x - (2 * LamT QM S3 Q hG x / (NN ED : FT m₁ m₂ m₃)) • (fun a => ψ (xK a))) := by
      rw [LamT_smul]; funext a; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ _ hx

/-- **step 2 (algebra)**: at a datum compatible with `ψ`, `ι(Λ v) = Σ_{s∈Δ} λ_s(ι ∘ v)` on `(𝒰)_T` -/
theorem lamSum_eq {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ) {Ω : Type} [Field Ω]
    (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
    (hc : ∀ y : Kzx m₁ m₂ m₃, ψb (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) y) = ι (QC2.psiK QM Q hG y))
    {v : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃} (hv : v ∈ QC2.substSpan (QC2.psiK QM Q hG) (quarterU ED Δ)) :
    ∑ s ∈ Δ, PInt.lamL ED ψb s (fun a => ι (v a)) = ι (LamT QM S3 Q hG v) := by
  classical
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, hh, rfl⟩ := hx
    have e1 : ∀ s, PInt.lamL ED ψb s (fun a => ι (QC2.vmap (QC2.psiK QM Q hG) h a)) =
        ψb (ED.lam s (toBar h)) := by
      intro s
      rw [lam_map]
      congr 1; funext a
      exact (hc (h a)).symm
    simp only [e1]
    rw [← map_sum]
    have h1 := QSect.trace_Kz hΔ hh
    have hf : polyBar (S3.f 0) ≠ 0 := fun h0 =>
      f0_ne QM S3 ((algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective (h0.trans (map_zero _).symm))
    have e2 : ∑ s ∈ Δ, ED.lam s (toBar h) =
        algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)
          ((∑ a, algebraMap _ (Kzx m₁ m₂ m₃) (QSect.Lvec (S3.f 0) a) * h a) / algebraMap _ _ (S3.f 0)) := by
      rw [map_div₀, h1]
      show _ = polyBar (S3.f 0) * _ / polyBar (S3.f 0)
      rw [mul_div_cancel_left₀ _ hf]
    rw [e2, hc, LamT, map_div₀, map_sum]
    simp only [map_mul]
    rfl
  | zero =>
    have h0 : LamT QM S3 Q hG 0 = 0 := by simp [LamT]
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [PInt.lamL]
  | add x y _ _ hx hy =>
    rw [LamT_add, map_add, ← hx, ← hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [PInt.lamL, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  | smul r x _ hx =>
    rw [LamT_smul, map_mul, ← hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := PInt.lamL_smul ED ψb s (ι r) (fun a => ι (x a))
    rw [← this]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]

end trace

/-- `T` is a unit at a datum over a root of unity (`val_TF_eq_one`, copied) -/
theorem val_TF_eq_oneC (Q : ℕ) {Ω : Type} [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ) (hw : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (n : ℕ) (hn : w (ι (TF - cC (zeta Q ^ n))) < 1) : w (ι TF) = 1 := by
  have hz : w (ι (cC (zeta Q ^ n))) = 1 := by
    show w (ι (cF (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n)))) = 1
    refine hw _ ?_
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℂ (Fp m₁ m₂ m₃)).injective]
    exact pow_ne_zero _ (Complex.exp_ne_zero _)
  have e : ι TF = ι (TF - cC (zeta Q ^ n)) + ι (cC (zeta Q ^ n)) := by rw [← ι.map_add, sub_add_cancel]
  rw [e, Valuation.map_add_eq_of_lt_right w (by rw [hz]; exact hn), hz]

/-! ## Laurent polynomials at a datum -/

theorem val_laurent_le {Ω : Type} [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ) (hw : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (hT : w (ι TF) = 1) (f : LaurentPolynomial (Fp m₁ m₂ m₃)) :
    w (ι (algebraMap _ (FTA m₁ m₂ m₃) f)) ≤ 1 := by
  have hv : ∀ k : Fp m₁ m₂ m₃, (w.comap ι) (cF k) ≤ 1 := fun k => by
    by_cases hk : k = 0
    · rw [hk, map_zero, map_zero]; exact zero_le_one
    · exact (hw k hk).le
  exact PInt.val_alg_le (w.comap ι) hv f fun k _ => by
    show w (ι (TF ^ k)) ≤ 1
    rw [map_zpow₀, map_zpow₀, hT, one_zpow]

theorem val_laurent_unit (Q : ℕ) [NeZero Q] {Ω : Type} [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ) (hw : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (r : ℕ) (hr : w (ι (TF - cC (zeta Q ^ r))) < 1) (f : LaurentPolynomial (Fp m₁ m₂ m₃))
    (hf : QC2.evS Q r f ≠ 0) : w (ι (algebraMap _ (FTA m₁ m₂ m₃) f)) = 1 := by
  classical
  have hT := val_TF_eq_oneC Q ι w hw r hr
  set e := QC2.evS Q r f with he
  set g := f - LaurentPolynomial.C e with hg
  have hπ : ∀ k : ℕ, w (ι (algebraMap _ (FTA m₁ m₂ m₃)
      ((LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ r))) ^ k))) =
      w (ι (TF - cC (zeta Q ^ r))) ^ k := fun k => by
    rw [map_pow, map_pow, map_pow, map_sub]; rfl
  have hge : QC2.evS Q r g = 0 := by rw [hg, map_sub, QC2.evS_C, sub_self]
  have hglt : w (ι (algebraMap _ (FTA m₁ m₂ m₃) g)) < 1 := by
    by_cases hg0 : g = 0
    · rw [hg0, map_zero, map_zero, map_zero]; exact zero_lt_one
    obtain ⟨k, g', hgk, hg'⟩ := QSums.exists_pow_mul (QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r) hg0
    have hk : k ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hgk
      rw [hgk] at hge
      exact hg' hge
    have e1 : ((QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r : (Fp m₁ m₂ m₃)ˣ) : Fp m₁ m₂ m₃) =
        algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ r) := by
      simp [QBun.ptS, zpow_natCast]
    rw [hgk, e1, map_mul, map_mul, map_mul, hπ]
    calc w (ι (TF - cC (zeta Q ^ r))) ^ k * w (ι (algebraMap _ (FTA m₁ m₂ m₃) g'))
        ≤ w (ι (TF - cC (zeta Q ^ r))) ^ k * 1 := by
          gcongr; exact val_laurent_le ι w hw hT g'
      _ < 1 := by rw [mul_one]; exact pow_lt_one₀ zero_le hr hk
  have hf' : f = LaurentPolynomial.C e + g := by rw [hg]; ring
  have hce : w (ι (algebraMap _ (FTA m₁ m₂ m₃) (LaurentPolynomial.C e))) = 1 := hw e hf
  rw [hf', map_add, map_add, Valuation.map_add_eq_of_lt_left w (by rw [hce]; exact hglt), hce]

/-! ## the theorem -/

theorem evS_gvec_list (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (r : ℕ) (hr : r < Q / 4) (l : Fin 3) :
    QC2.evS Q r (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
      QC2.gvec QM Q QC2.pvec a) = 0 := by
  simp only [QC2.gvec]
  rw [Finset.sum_comm]
  rw [map_sum]
  refine Finset.sum_eq_zero fun a' _ => ?_
  rw [← Finset.mul_sum, map_mul]
  have := QInt.Chart.rows_vanish QM Q hG r hr a' l
  rw [QBun.evL_ptS] at this
  rw [this, mul_zero]

/-- **`QNoPoleSumsK`** (the main risk of piece (ii)), by the trace route -/
theorem qNoPoleSumsK : QNoPoleSumsK := by
  classical
  intro hb m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨ql, hql, HL⟩ := QC.exists_listGrid QM
  obtain ⟨Q₅, H5⟩ := gridNondeg_trio QM.T clC
  refine ⟨ql, Q₅, hql, fun Q _ hadm hQ kQ c hU hK H n hn l => ?_⟩
  have hG := HL Q hadm
  obtain ⟨hdet, hinj⟩ := H5 Q hQ
  set Δ := QC2.galOrbit ED i₀ with hΔdef
  set Y := qWinField QM.T Q kQ c with hYdef
  set lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉ with hlo
  set hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + (kQ : ℤ) with hhi
  set y : Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃) := fun a => ∑ u ∈ Finset.Icc (lo a) (hi a),
    LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * LaurentPolynomial.T u with hydef
  obtain ⟨θ, hθ1, hθ2⟩ := QSect.transfer QM Q hG
  have hvy : ∀ a, θ (Y a) = algebraMap _ (FT m₁ m₂ m₃) (y a) := fun a => hθ2 lo hi c a
  -- `ψ(y) ∈ (𝒰)_T`
  have hyU : (fun a => algebraMap _ (FT m₁ m₂ m₃) (y a)) ∈ QC2.substSpan (QC2.psiK QM Q hG) (quarterU ED Δ) := by
    have key : ∀ {v : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃}, v ∈ quarterUQ ED Δ Q →
        (fun a => θ (v a)) ∈ QC2.substSpan (QC2.psiK QM Q hG) (quarterU ED Δ) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨Y', hY', rfl⟩ := hx
        refine Submodule.subset_span ⟨fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y' a), hY', ?_⟩
        funext a
        show QC2.psiK QM Q hG (algebraMap _ (Kzx m₁ m₂ m₃) (Y' a)) = θ (algebraMap _ (Trio.KT m₁ m₂ m₃) (substTQ Q (Y' a)))
        rw [QC2.psiK_alg, hθ1]
      | zero =>
        have : (fun a : Idx m₁ m₂ m₃ => θ ((0 : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃) a)) = 0 := by funext a; simp
        rw [this]; exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        have : (fun a => θ ((x + y) a)) = (fun a => θ (x a)) + fun a => θ (y a) := by funext a; simp
        rw [this]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have : (fun a => θ ((r • x) a)) = θ r • fun a => θ (x a) := by funext a; simp
        rw [this]; exact Submodule.smul_mem _ _ hx
    have := key hU
    have e : (fun a => θ (Y a)) = fun a => algebraMap _ (FT m₁ m₂ m₃) (y a) := funext hvy
    rwa [e] at this
  -- `ι ∘ ψ(y)` is the substituted section
  have hsec : ∀ a, (algebraMap _ (FT m₁ m₂ m₃) (y a) : FTA m₁ m₂ m₃) = secFR QM.T Q lo hi c a := by
    intro a
    rw [hydef, secFR, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, ← PInt.TF_zpow]
    rfl
  -- a datum over `ζ^n`
  obtain ⟨Ω, _, ι, ψb, Γ, _, w, hc₀, hw, hnlt⟩ := exists_datumC QM.T Q hinj n
  obtain ⟨κ, hκ, hT⟩ := exists_compatTC QM.T Q hinj ι ψb hc₀
  have hcψ := compat_psiKC QM Q hG hκ hT
  have hSD : SDatum QM.T Q κ ι ψb w := ⟨hκ, hT, hw, n, hn, hnlt⟩
  -- step 2: `τ` is regular at `ζ^n`
  set τ := LamT QM S3 Q hG (fun a => algebraMap _ (FT m₁ m₂ m₃) (y a)) with hτ
  have hτle : w (ι τ) ≤ 1 := by
    rw [hτ, ← lamSum_eq QM S3 ED Q hG hΔ ι ψb hcψ hyU]
    refine Valuation.map_sum_le w fun s hs => ?_
    have e := lamT_eqC hT hdet ED s lo hi c
    have h1 : w (ψb (lamT ED s κ (fieldXRange QM.T Q lo hi c))) ≤ 1 := H s hs κ Ω ι ψb Γ w hSD
    rw [e] at h1
    have e2 : (fun a => ι (algebraMap _ (FT m₁ m₂ m₃) (y a))) = fun a => ι (secFR QM.T Q lo hi c a) := by
      funext a; rw [hsec a]
    rw [e2]; exact h1
  have hTw := val_TF_eq_oneC Q ι w hw n hnlt
  obtain ⟨a₁, b₁, hb₁, hτab⟩ := IsFractionRing.div_surjective (A := LaurentPolynomial (Fp m₁ m₂ m₃)) τ
  have hb₁0 : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁
  obtain ⟨ar, br, hbr, hτr⟩ : ∃ ar br : LaurentPolynomial (Fp m₁ m₂ m₃), QC2.evS Q n br ≠ 0 ∧
      τ * algebraMap _ (FT m₁ m₂ m₃) br = algebraMap _ (FT m₁ m₂ m₃) ar := by
    by_cases ha0 : a₁ = 0
    · refine ⟨0, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
      rw [← hτab, ha0]; simp
    obtain ⟨j, a', ha', hav⟩ := QSums.exists_pow_mul (QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n) ha0
    obtain ⟨k, b', hb', hbv⟩ := QSums.exists_pow_mul (QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n) hb₁0
    set π : LaurentPolynomial (Fp m₁ m₂ m₃) := LaurentPolynomial.T 1 - LaurentPolynomial.C
      ((QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n : (Fp m₁ m₂ m₃)ˣ) : Fp m₁ m₂ m₃) with hπdef
    have hwπ : w (ι (algebraMap _ (FTA m₁ m₂ m₃) π)) < 1 := by
      have e1 : ((QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n : (Fp m₁ m₂ m₃)ˣ) : Fp m₁ m₂ m₃) =
          algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n) := by simp [QBun.ptS, zpow_natCast]
      rw [hπdef, e1, map_sub]; exact hnlt
    have hπ0 : w (ι (algebraMap _ (FTA m₁ m₂ m₃) π)) ≠ 0 := by
      intro h0
      have : algebraMap _ (FTA m₁ m₂ m₃) π = 0 := by
        have := (Valuation.zero_iff w).1 h0
        exact (map_eq_zero_iff ι ι.injective).1 this
      have h2 : π = 0 := IsFractionRing.injective _ (FTA m₁ m₂ m₃) (this.trans (map_zero _).symm)
      rw [hπdef] at h2
      exact QC.T_sub_C_ne_zero _ h2
    have hwa' := val_laurent_unit Q ι w hw n hnlt a' hav
    have hwb' := val_laurent_unit Q ι w hw n hnlt b' hbv
    have hjk : k ≤ j := by
      by_contra hlt
      push Not at hlt
      apply absurd hτle
      have hpos : 0 < w (ι (algebraMap _ (FTA m₁ m₂ m₃) π)) := zero_lt_iff.2 hπ0
      rw [not_le, ← hτab, ha', hb']
      simp only [map_div₀, map_mul, map_pow, hwa', hwb', mul_one]
      rw [show k = j + (k - j) by omega, pow_add, div_mul_cancel_left₀ (pow_ne_zero _ hπ0)]
      rw [one_lt_inv₀ (pow_pos hpos _)]
      exact pow_lt_one₀ zero_le hwπ (by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    refine ⟨π ^ d * a', b', hbv, ?_⟩
    have hb'0 : algebraMap _ (FT m₁ m₂ m₃) b' ≠ 0 := fun h0 => by
      rw [h0, map_zero, map_zero] at hwb'; exact zero_ne_one hwb'
    have hπk : (algebraMap _ (FT m₁ m₂ m₃) π) ^ k ≠ 0 :=
      pow_ne_zero _ (fun h0 => hπ0 (by rw [h0, map_zero, map_zero]))
    rw [← hτab, ha', hb', map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, pow_add,
      div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hπk hb'0)]
    ring
  -- step 3: `sums_vanish` on `traceZero ED univ`
  have hN := NN_pos QM ED (i₀ := i₀) hd
  haveI hcz : CharZero (FT m₁ m₂ m₃) :=
    charZero_of_injective_ringHom ((cF : Fp m₁ m₂ m₃ →+* FTA m₁ m₂ m₃).comp (algebraMap ℂ (Fp m₁ m₂ m₃))).injective
  haveI hczp : CharZero (Fp m₁ m₂ m₃) := charZero_of_injective_ringHom (algebraMap ℂ (Fp m₁ m₂ m₃)).injective
  set xL : Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃) := fun a => QC2.gvec QM Q QC2.pvec a with hxL
  have hψx : ∀ a, QC2.psiK QM Q hG (xK a) = algebraMap _ (FT m₁ m₂ m₃) (xL a) := fun a => by
    rw [xK, genPt, QC2.psiK_alg, QC2.sigmaH_some]
  set y₁ : Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃) :=
    fun a => (NN ED : LaurentPolynomial (Fp m₁ m₂ m₃)) * br * y a - 2 * ar * xL a with hy₁
  have hy₁mem : (fun a => algebraMap _ (FT m₁ m₂ m₃) (y₁ a)) ∈
      QC2.substSpan (QC2.psiK QM Q hG) (QSect.traceZero ED Finset.univ) := by
    have h0 := decomp_mem QM S3 ED Q hG hΔ hN hyU
    have e : (fun a => algebraMap _ (FT m₁ m₂ m₃) (y₁ a)) =
        ((NN ED : FT m₁ m₂ m₃) * algebraMap _ (FT m₁ m₂ m₃) br) •
          ((fun a => algebraMap _ (FT m₁ m₂ m₃) (y a)) -
            (2 * τ / (NN ED : FT m₁ m₂ m₃)) • fun a => QC2.psiK QM Q hG (xK a)) := by
      funext a
      have hNF : (NN ED : FT m₁ m₂ m₃) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      simp only [hy₁, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_sub, map_mul, map_natCast, map_ofNat, hψx]
      rw [← hτr]
      field_simp
    rw [e]; exact Submodule.smul_mem _ _ h0
  have hn4 : n < Q / 4 := by
    have hm : ⌊QM.T.A.mass * Q⌋₊ = Q / 4 := by
      rw [QM.massA, show (1 / 4 : ℝ) * Q = (Q : ℝ) / 4 by ring]
      exact Nat.floor_div_eq_div Q 4
    rwa [hm] at hn
  have h3 := QSums.sums_vanish QM Q hG (QSect.traceZero ED Finset.univ) (QSect.sums_traceZero hb QM S3 ED Finset.univ)
    y₁ hy₁mem l n hn4
  have h4 : QC2.evS Q n (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), xL a) = 0 :=
    evS_gvec_list QM Q hG n hn4 l
  have hsumy : QC2.evS Q n (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) = 0 := by
    have e : (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y₁ a) =
        (NN ED : LaurentPolynomial (Fp m₁ m₂ m₃)) * br *
          (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) -
        2 * ar * (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), xL a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [e] at h3
    simp only [map_sub, map_mul, h4, mul_zero, sub_zero] at h3
    have hNF : QC2.evS Q n (NN ED : LaurentPolynomial (Fp m₁ m₂ m₃)) ≠ 0 := by
      rw [map_natCast]; exact Nat.cast_ne_zero.2 hN.ne'
    exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero hNF hbr)
  -- step 4: back to the coefficients
  apply (IsFractionRing.injective (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃))
  rw [map_zero, ← hsumy, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_mul, QC2.evS_C, QC2.evS_T, zpow_natCast]
  congr 1

/-- **piece (ii) of the split, proved** -/
theorem qSectionPoleOfNonGxK : QSectionPoleOfNonGxK := qSectionPoleOfNonGxK_of qNoPoleSumsK

end Sep

end S45

end Circle
