import P.S3.OrbitTransport

/-!
# S3/OrbitInject — B3.11: a nonzero section gives a nonzero field (`fieldX c ≠ 0`)

Source: w2-a6.tex, Proposition `lem:w2-posfields` writes sections "in the variables `p` (through `x_i = G_i(T)ᵀ p_i`)";
that a nonzero section is a nonzero field is implicit there (`G_i` is generically invertible, Lemma `w2-inputs`(a)).

`φ = IK.phi : ℂ[p][T^±] → ℂ(T, x)` is `p ↦ (Gᵀ)⁻¹ x`, `T ↦ T`. With `A = adj(Gᵀ)` (entries in `ℂ[T^±]`):
* `θ̂ : p ↦ A p` and `ι : p ↦ x` give `ι(θ̂ F) = det(Gᵀ)^D φ(F)` for `F` with coefficients homogeneous of degree `D`;
* `ψ̂ : p ↦ Gᵀ p` gives `ψ̂(θ̂ F) = det(Gᵀ)^D F`;
* `ι` is injective (`ℂ[T^±, x] ⊆ ℂ(T, x)`).
So `φ(F) = 0` forces `F = 0` (`phi_injective_homog`), and a nonzero section of `GammaSet` has a nonzero
field (`fieldX_ne_zero`).
-/

open Finset Circle MvPolynomial LaurentPolynomial Matrix
open Circle.Trio (KT varT varX)

set_option linter.unusedSectionVars false

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

/-- two ring maps out of `ℂ[T^±]` agreeing on constants and `T` agree -/
theorem laurent_ext {S : Type*} [CommRing S] (f g : ℂ[T;T⁻¹] →+* S) (hC : ∀ z, f (𝐂 z) = g (𝐂 z))
    (hT : f (𝐓 1) = g (𝐓 1)) : f = g := by
  have hinv : f (𝐓 (-1)) = g (𝐓 (-1)) := by
    have h1 : f (𝐓 (-1)) * f (𝐓 1) = 1 := by rw [← map_mul, ← T_add]; simp
    have h2 : g (𝐓 (-1)) * g (𝐓 1) = 1 := by rw [← map_mul, ← T_add]; simp
    calc f (𝐓 (-1)) = f (𝐓 (-1)) * (g (𝐓 1) * g (𝐓 (-1))) := by rw [mul_comm (g _), h2, mul_one]
      _ = (f (𝐓 (-1)) * f (𝐓 1)) * g (𝐓 (-1)) := by rw [hT]; ring
      _ = g (𝐓 (-1)) := by rw [h1, one_mul]
  have hTn : ∀ n : ℤ, f (𝐓 n) = g (𝐓 n) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [T_add, map_mul, map_mul, ih, hT]
    | pred n ih => rw [sub_eq_add_neg, T_add, map_mul, map_mul, ih, hinv]
  refine RingHom.ext fun F => ?_
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a => rw [map_mul, map_mul, hC, hTn]

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)
  (hne : ∀ a, (T.digitsOfArc Q closed a).Nonempty)

/-- `Gᵀ` over `ℂ[T^±]` -/
def G0T : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ[T;T⁻¹] := fun a b =>
  if listOf b = listOf a then
    ∑ u ∈ T.digitsOfArc Q closed a, 𝐂 (zeta Q ^ ((jIndex b : ℤ) * u) / T.Dprime Q closed (listOf a) u) * 𝐓 u
  else 0

/-- the unit `T` of `ℂ[p][T^±]` -/
def unitT : (Rp[T;T⁻¹])ˣ := ⟨𝐓 1, 𝐓 (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

theorem unitT_zpow (u : ℤ) : ((unitT : (Rp[T;T⁻¹])ˣ) ^ u).val = 𝐓 u := by
  induction u using Int.induction_on with
  | zero => simp
  | succ n ih => rw [_root_.zpow_add, zpow_one, Units.val_mul, ih, T_add]; rfl
  | pred n ih =>
    rw [_root_.zpow_sub, zpow_one, Units.val_mul, ih, sub_eq_add_neg, T_add]
    congr 1

/-- `ℂ[T^±] → ℂ[p][T^±]` -/
def κ : ℂ[T;T⁻¹] →+* Rp[T;T⁻¹] := LaurentPolynomial.eval₂ ιL unitT

/-- the unit `T` of `ℂ(T, x)` -/
def unitVT : (KT m₁ m₂ m₃)ˣ := Units.mk0 varT IK.varT_ne_zero

/-- `ι : ℂ[p][T^±] → ℂ(T, x)`, `p ↦ x`, `T ↦ T` -/
def ιK : Rp[T;T⁻¹] →+* KT m₁ m₂ m₃ :=
  LaurentPolynomial.eval₂ (aeval varX : Rp →ₐ[ℂ] KT m₁ m₂ m₃).toRingHom unitVT

/-- evaluation of `ℂ[T^±]` at `varT` -/
def evT : ℂ[T;T⁻¹] →+* KT m₁ m₂ m₃ := LaurentPolynomial.eval₂ (algebraMap ℂ (KT m₁ m₂ m₃)) unitVT

theorem phi_κ : (IK.phi T Q closed).comp (κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = evT := by
  refine laurent_ext _ _ (fun z => ?_) ?_
  · rw [RingHom.comp_apply, κ, evT, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C, ιL, RingHom.comp_apply,
      IK.phi_C, aeval_C]
  · rw [RingHom.comp_apply, κ, evT, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, zpow_one, zpow_one]
    simp only [unitT, unitVT, Units.val_mk0]
    rw [IK.phi_T, zpow_one]

theorem ιK_κ : (ιK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comp κ = evT := by
  refine laurent_ext _ _ (fun z => ?_) ?_
  · rw [RingHom.comp_apply, κ, evT, ιK, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C, ιL, RingHom.comp_apply,
      LaurentPolynomial.eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
  · rw [RingHom.comp_apply, κ, evT, ιK, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, zpow_one, zpow_one]
    simp only [unitT, unitVT, Units.val_mk0]
    rw [LaurentPolynomial.eval₂_T, zpow_one]; rfl

theorem evT_G0T : (G0T T Q closed).map evT = (T.Gmat Q closed).transpose := by
  ext a b
  simp only [map_apply, transpose_apply, G0T, Trio.Gmat]
  split_ifs
  · rw [map_sum]; refine sum_congr rfl fun u _ => ?_
    rw [map_mul, evT, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]; rfl
  · exact map_zero _

/-- `det Gᵀ` and `adj Gᵀ` over `ℂ[T^±]` -/
def det0 : ℂ[T;T⁻¹] := (G0T T Q closed).det
def adj0 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ[T;T⁻¹] := (G0T T Q closed).adjugate

theorem evT_det0 : evT (det0 T Q closed) = (T.Gmat Q closed).transpose.det := by
  rw [det0, RingHom.map_det, RingHom.mapMatrix_apply, evT_G0T]

theorem evT_adj0 : (adj0 T Q closed).map evT = (T.Gmat Q closed).transpose.adjugate := by
  rw [adj0, show (G0T T Q closed).adjugate.map evT = evT.mapMatrix (G0T T Q closed).adjugate from rfl,
    RingHom.map_adjugate, RingHom.mapMatrix_apply, evT_G0T]

include hne in
theorem det0_ne_zero : κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (det0 T Q closed) ≠ 0 := by
  intro h
  have := congrArg (IK.phi T Q closed) h
  rw [← RingHom.comp_apply, phi_κ, evT_det0, map_zero, det_transpose] at this
  exact IK.Gmat_det_ne_zero T Q closed hne this

/-- `θ : p ↦ A p` on coefficients -/
def θc : Rp →+* Rp[T;T⁻¹] := eval₂Hom ιL fun b => ∑ b', κ (adj0 T Q closed b b') * 𝐂 (X b')
def θh : Rp[T;T⁻¹] →+* Rp[T;T⁻¹] := LaurentPolynomial.eval₂ (θc T Q closed) unitT

/-- `ψ : p ↦ Gᵀ p` on coefficients -/
def ψc : Rp →+* Rp[T;T⁻¹] := eval₂Hom ιL fun b => ∑ b', κ (G0T T Q closed b b') * 𝐂 (X b')
def ψh : Rp[T;T⁻¹] →+* Rp[T;T⁻¹] := LaurentPolynomial.eval₂ (ψc T Q closed) unitT

theorem ψh_κ : (ψh T Q closed).comp κ = κ := by
  refine laurent_ext _ _ (fun z => ?_) ?_
  · show LaurentPolynomial.eval₂ (ψc T Q closed) unitT (LaurentPolynomial.eval₂ ιL unitT (𝐂 z)) =
      LaurentPolynomial.eval₂ ιL unitT (𝐂 z)
    rw [LaurentPolynomial.eval₂_C, ιL, RingHom.comp_apply, LaurentPolynomial.eval₂_C, ψc, coe_eval₂Hom,
      MvPolynomial.eval₂_C]; rfl
  · show LaurentPolynomial.eval₂ (ψc T Q closed) unitT (LaurentPolynomial.eval₂ ιL unitT (𝐓 1)) =
      LaurentPolynomial.eval₂ ιL unitT (𝐓 1)
    simp only [LaurentPolynomial.eval₂_T, unitT_zpow]

theorem ψh_C (r : Rp) : ψh T Q closed (𝐂 r) = ψc T Q closed r := by rw [ψh, LaurentPolynomial.eval₂_C]
theorem θh_C (r : Rp) : θh T Q closed (𝐂 r) = θc T Q closed r := by rw [θh, LaurentPolynomial.eval₂_C]

theorem ψh_θc_X (b : Idx m₁ m₂ m₃) :
    ψh T Q closed (θc T Q closed (X b)) = κ (det0 T Q closed) * 𝐂 (X b) := by
  classical
  have hψκ : ∀ y, ψh T Q closed (κ y) = κ y := fun y => by rw [← RingHom.comp_apply, ψh_κ]
  rw [θc, coe_eval₂Hom, eval₂_X, map_sum]
  simp only [map_mul, hψκ, ψh_C, ψc, coe_eval₂Hom, eval₂_X, mul_sum]
  rw [sum_comm]
  have hadj : adj0 T Q closed * G0T T Q closed = det0 T Q closed • (1 : Matrix _ _ _) := adjugate_mul _
  have : ∀ b'', ∑ b', κ (adj0 T Q closed b b') * (κ (G0T T Q closed b' b'') * 𝐂 (X b'')) =
      κ ((adj0 T Q closed * G0T T Q closed) b b'') * 𝐂 (X b'') := by
    intro b''
    rw [Matrix.mul_apply, map_sum, sum_mul]
    refine sum_congr rfl fun b' _ => by rw [map_mul]; ring
  rw [sum_congr rfl fun b'' _ => this b'', hadj]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single b]
  · simp
  · intro b'' _ hb; rw [if_neg (Ne.symm hb), map_zero, zero_mul]
  · simp

/-- `ψ̂(θ(r)) = det^D r` for `r` with all monomials of total degree `D` -/
theorem ψh_θc (r : Rp) (D : ℕ) (hr : ∀ m ∈ r.support, ∑ i, m i = D) :
    ψh T Q closed (θc T Q closed r) = κ (det0 T Q closed) ^ D * 𝐂 r := by
  have h1 : (ψh T Q closed).comp (θc T Q closed) = eval₂Hom ιL fun b => κ (det0 T Q closed) * 𝐂 (X b) :=
    MvPolynomial.ringHom_ext (fun z => by
      rw [RingHom.comp_apply, θc, coe_eval₂Hom, MvPolynomial.eval₂_C, coe_eval₂Hom, MvPolynomial.eval₂_C, ιL,
        RingHom.comp_apply, ψh_C, ψc, coe_eval₂Hom, MvPolynomial.eval₂_C]; rfl)
      (fun b => by rw [RingHom.comp_apply, ψh_θc_X, coe_eval₂Hom, eval₂_X])
  have h2 : (eval₂Hom (ιL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) fun b => 𝐂 (X b)) = 𝐂 :=
    MvPolynomial.ringHom_ext (fun z => by simp [ιL]) (fun b => by simp)
  rw [← RingHom.comp_apply, h1, coe_eval₂Hom, eval₂_mul_homog _ _ _ _ D hr, ← coe_eval₂Hom, h2]

include hne in
theorem ιK_θc (r : Rp) (D : ℕ) (hr : ∀ m ∈ r.support, ∑ i, m i = D) :
    ιK (θc T Q closed r) = (T.Gmat Q closed).transpose.det ^ D * aeval (T.pOfX Q closed) r := by
  have hG : IsUnit (T.Gmat Q closed).transpose.det := by
    rw [det_transpose]; exact isUnit_iff_ne_zero.2 (IK.Gmat_det_ne_zero T Q closed hne)
  have hικ : ∀ y, ιK (κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) y) = evT y := fun y => by
    rw [← RingHom.comp_apply, ιK_κ]
  have hval : (fun b => ιK (∑ b', κ (adj0 T Q closed b b') * 𝐂 (X b'))) =
      fun b => (T.Gmat Q closed).transpose.det * T.pOfX Q closed b := by
    funext b
    simp only [map_sum, map_mul, hικ]
    simp only [ιK, LaurentPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    have h1 : (T.Gmat Q closed).transpose.adjugate *ᵥ varX =
        (T.Gmat Q closed).transpose.det • T.pOfX Q closed := by
      rw [Trio.pOfX, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, smul_smul,
        mul_inv_cancel₀ (isUnit_iff_ne_zero.1 hG), one_smul]
    have h2 := congrFun h1 b
    rw [← evT_adj0] at h2
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
  have h1 : (ιK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comp (θc T Q closed) =
      eval₂Hom (algebraMap ℂ (KT m₁ m₂ m₃)) fun b => ιK (∑ b', κ (adj0 T Q closed b b') * 𝐂 (X b')) :=
    MvPolynomial.ringHom_ext (fun z => by
      rw [RingHom.comp_apply, θc, coe_eval₂Hom, MvPolynomial.eval₂_C, coe_eval₂Hom, MvPolynomial.eval₂_C, ιL,
        RingHom.comp_apply, ιK, LaurentPolynomial.eval₂_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C])
      (fun b => by rw [RingHom.comp_apply, θc, coe_eval₂Hom, eval₂_X, coe_eval₂Hom, eval₂_X])
  rw [← RingHom.comp_apply, h1, hval, coe_eval₂Hom, eval₂_mul_homog _ _ _ _ D hr, ← aeval_def]

/-- `ι` is injective -/
theorem ιK_injective : Function.Injective (ιK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow F
  have h1 : ιK (Polynomial.toLaurent f) = 0 := by rw [hf, map_mul, hF, zero_mul]
  have h2 : ιK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (Polynomial.toLaurent f) =
      algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (KT m₁ m₂ m₃) ((optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm f) := by
    rw [ιK, eval₂_toLaurent]
    have e : (Polynomial.eval₂RingHom (aeval varX : Rp →ₐ[ℂ] KT m₁ m₂ m₃).toRingHom (unitVT : (KT m₁ m₂ m₃)ˣ).val) =
        (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (KT m₁ m₂ m₃)).comp
          (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm.toRingEquiv.toRingHom := by
      refine Polynomial.ringHom_ext (fun r => ?_) ?_
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          RingHom.coe_comp, Function.comp_apply]
        have hsym : (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm (Polynomial.C r) = rename some r := by
          rw [AlgEquiv.symm_apply_eq]
          induction r using MvPolynomial.induction_on with
          | C z => rw [rename_C, optionEquivLeft_C]
          | add p q hp hq => simp only [map_add, hp, hq]
          | mul_X p b hp => simp only [map_mul, hp, rename_X, optionEquivLeft_X_some]
        have hren : ∀ r : Rp, aeval varX r = algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (KT m₁ m₂ m₃) (rename some r) := by
          intro r
          induction r using MvPolynomial.induction_on with
          | C z => rw [aeval_C, rename_C, algebraMap_C]
          | add p q hp hq => simp only [map_add, hp, hq]
          | mul_X p b hp => simp only [map_mul, hp, aeval_X, rename_X]; rfl
        change aeval varX r = algebraMap _ _ ((optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm (Polynomial.C r))
        rw [hsym, hren]
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.coe_comp, Function.comp_apply]
        have : (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm Polynomial.X = X none := by
          rw [AlgEquiv.symm_apply_eq, optionEquivLeft_X_none]
        change (unitVT : (KT m₁ m₂ m₃)ˣ).val = algebraMap _ _ ((optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm Polynomial.X)
        rw [this]; rfl
    exact congrArg (fun φ : Polynomial Rp →+* KT m₁ m₂ m₃ => φ f) e
  rw [h2] at h1
  have h3 := (IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (KT m₁ m₂ m₃)) (h1.trans (map_zero _).symm)
  have h4 : f = 0 := (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm.injective (h3.trans (map_zero _).symm)
  rw [h4, map_zero] at hf
  have hu : IsUnit (𝐓 (n : ℤ) : Rp[T;T⁻¹]) := isUnit_T _
  exact (hu.mul_left_eq_zero.1 hf.symm)

theorem θh_T (u : ℤ) : θh T Q closed (𝐓 u) = 𝐓 u := by rw [θh, eval₂_T, unitT_zpow]
theorem ψh_T (u : ℤ) : ψh T Q closed (𝐓 u) = 𝐓 u := by rw [ψh, eval₂_T, unitT_zpow]
theorem ιK_T (u : ℤ) : ιK (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (𝐓 u) = varT ^ u := by
  rw [ιK, eval₂_T, Units.val_zpow_eq_zpow_val]; rfl

include hne in
/-- **`φ` is injective on Laurent polynomials whose coefficients are homogeneous of one degree** -/
theorem phi_injective_homog (F : Rp[T;T⁻¹]) (D : ℕ) (hF : ∀ u, ∀ m ∈ (F.coeff u).support, ∑ i, m i = D)
    (h0 : IK.phi T Q closed F = 0) : F = 0 := by
  have hD := det0_ne_zero T Q closed hne
  have hexp := eq_sum_coeff F F.coeff.support (fun e he => Finsupp.mem_support_iff.2 he)
  have hθ : ιK (θh T Q closed F) = (T.Gmat Q closed).transpose.det ^ D * IK.phi T Q closed F := by
    rw [hexp]
    simp only [map_sum, map_mul, mul_sum, θh_C, θh_T, ιK_T, IK.phi_C, IK.phi_T]
    refine sum_congr rfl fun u _ => ?_
    rw [ιK_θc T Q closed hne _ D (hF u)]; ring
  rw [h0, mul_zero] at hθ
  have h1 : θh T Q closed F = 0 := ιK_injective (hθ.trans (map_zero _).symm)
  have h2 : ψh T Q closed (θh T Q closed F) = κ (det0 T Q closed) ^ D * F := by
    conv_lhs => rw [hexp]
    conv_rhs => rw [hexp]
    simp only [map_sum, map_mul, mul_sum, θh_C, ψh_T, θh_T]
    refine sum_congr rfl fun u _ => ?_
    rw [ψh_θc T Q closed _ D (hF u)]; ring
  rw [h1, map_zero] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hD)

include hne in
/-- **a nonzero section has a nonzero field** -/
theorem fieldX_ne_zero (Rsp : SeparatedResponse m₁ m₂ m₃) {L dF k : ℕ} {c : Idx m₁ m₂ m₃ → ℤ → Rp}
    (hc : c ∈ T.GammaSet Rsp Q closed L dF k) (h0 : c ≠ 0) : T.fieldX Q closed c ≠ 0 := by
  obtain ⟨h1, h2, -, -⟩ := hc
  have hh : ∀ a u, MultiHomog (c a u) (degA dF a) := h2
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
  obtain ⟨u, hu⟩ := Function.ne_iff.1 ha
  intro hf
  have hYL : IK.YL T Q closed c a = 0 := by
    refine phi_injective_homog T Q closed hne _ (3 * dF + 1) (fun e m hm => ?_) ?_
    · have hcoef : (IK.YL T Q closed c a).coeff e = if e ∈ T.digitsOfArc Q closed a then c a e else 0 := by
        rw [IK.YL, AddMonoidAlgebra.coeff_sum]
        simp only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.single_apply]
        rw [sum_ite_eq]
      rw [hcoef] at hm
      split_ifs at hm
      · exact degree_of_multiHomog (hh a e) m hm
      · simp at hm
    · rw [IK.phi_YL, hf]; rfl
  have := congrArg (fun F : Rp[T;T⁻¹] => F.coeff u) hYL
  have hmem := (h1 a u hu).1
  rw [IK.YL, AddMonoidAlgebra.coeff_sum] at this
  simp only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single] at this
  rw [Finsupp.finsetSum_apply] at this
  simp only [Finsupp.single_apply] at this
  rw [sum_ite_eq, if_pos hmem] at this
  exact hu this

end S3.Orb
