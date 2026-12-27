import P.QD.QSectDefs2
import P.QD.QSectBridgeCore

/-!
# QD/QSectBridge — F1: the field homomorphism `θ : ℂ(T,x) → ℂ(p)(T)`, `T ↦ T`, `x ↦ G(T)ᵗ p`

`transfer : TransferStmt`: `θ (f(T^Q, x)) = σ(f)` and `θ (fieldXRange c a) = Σ_u c a u · T^u`. Built from
`BridgeCore.chi` (injective for `det G ≠ 0`, which comes from `QBun.full_frames`); `θ (pOfX) = p` from `QD3.gmat_pOfX`.
-/

open MvPolynomial Circle Circle.QC S3

noncomputable section

namespace Circle.QSect

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "FTT" => FT m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- coefficients `ℂ → ℂ(p)` on Laurent polynomials -/
def jmap : LaurentPolynomial ℂ →+* Lp := AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℂ (Fp m₁ m₂ m₃))

theorem jmap_C (c : ℂ) : jmap (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (LaurentPolynomial.C c) =
    LaurentPolynomial.C (algebraMap ℂ _ c) := by
  rw [jmap, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single, LaurentPolynomial.single_eq_C]

theorem jmap_T (n : ℤ) : jmap (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  rw [jmap, LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]
  rfl

/-- `G(T)` over `ℂ[T, T⁻¹]` -/
def g0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial ℂ) :=
  fun a' a => if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q (fun _ => true) a,
      LaurentPolynomial.C (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q (fun _ => true) (listOf a) u) *
        LaurentPolynomial.T u
  else 0

theorem jmap_g0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a' a : Idx m₁ m₂ m₃) :
    jmap (g0 T Q a' a) = gLaurent T Q a' a := by
  unfold g0 gLaurent
  split_ifs
  · simp only [map_sum, map_mul, jmap_C, jmap_T]
  · exact map_zero _

theorem det_g0_ne (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l) :
    (g0 QM.T Q).det ≠ 0 := by
  intro h0
  haveI : Nonempty (Idx m₁ m₂ m₃) := ⟨(QC2.exists_arc_QM QM 0).choose⟩
  obtain ⟨A0, -, d0, -, h1, -, hd0, -⟩ := QBun.full_frames QM Q hG
  have e : QBun.Gm QM Q = (g0 QM.T Q).map jmap := by
    ext a' a; simp only [QBun.Gm, Matrix.of_apply, Matrix.map_apply, jmap_g0]
  have hdet : (QBun.Gm QM Q).det = 0 := by
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have := congrArg Matrix.det h1
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact hd0 (pow_eq_zero_iff (Fintype.card_ne_zero) |>.1 this.symm)

theorem alg_T_zpow (u : ℤ) :
    (algebraMap Lp FTT (LaurentPolynomial.T 1)) ^ u = algebraMap Lp FTT (LaurentPolynomial.T u) := by
  have hn : ∀ n : ℕ, (algebraMap Lp FTT (LaurentPolynomial.T 1)) ^ n = algebraMap Lp FTT (LaurentPolynomial.T n) := by
    intro n; rw [← map_pow, LaurentPolynomial.T_pow, mul_one]
  rcases Int.eq_nat_or_neg u with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hn]
  · rw [zpow_neg, zpow_natCast, hn]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem transfer_aux (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l) :
    ∃ θ : Trio.KT m₁ m₂ m₃ →+* FT m₁ m₂ m₃,
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        θ (algebraMap _ (Trio.KT m₁ m₂ m₃) (substTQ Q f)) =
          algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (QC.sigmaH QM.T Q f)) ∧
      ∀ (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (a : Idx m₁ m₂ m₃),
        θ (fieldXRange QM.T Q lo hi c a) =
          algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
            (∑ u ∈ Finset.Icc (lo a) (hi a),
              LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * LaurentPolynomial.T u) := by
  classical
  have hC := jmap_C (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  have hT := jmap_T (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  have hdet := det_g0_ne QM Q hG
  set χ := BridgeCore.chi (jmap (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (g0 QM.T Q) with hχ
  have hχinj : Function.Injective χ := BridgeCore.chi_injective hC hT hdet
  have hinj : Function.Injective ((algebraMap Lp FTT).comp χ) :=
    (IsFractionRing.injective Lp FTT).comp hχinj
  let θ : Trio.KT m₁ m₂ m₃ →+* FTT := IsFractionRing.lift hinj
  have hθ : ∀ f : SZ, θ (algebraMap SZ (Trio.KT m₁ m₂ m₃) f) = algebraMap Lp FTT (χ f) :=
    fun f => IsFractionRing.lift_algebraMap hinj f
  have hχC : ∀ c : ℂ, χ (MvPolynomial.C c) = LaurentPolynomial.C (algebraMap ℂ _ c) := by
    intro c
    simp [hχ, BridgeCore.chi, BridgeCore.e1, BridgeCore.lin, BridgeCore.e3, hC]
  have hχsome : ∀ a, χ (MvPolynomial.X (some a)) = QC2.gvec QM Q QC2.pvec a := by
    intro a
    rw [hχ, BridgeCore.chi_some]
    simp only [jmap_g0, QC2.gvec, QC2.pvec]
  have hχnone : χ (MvPolynomial.X none) = LaurentPolynomial.T 1 := by
    rw [hχ]; first | exact BridgeCore.chi_none hT _ | exact BridgeCore.chi_none hC _ | exact BridgeCore.chi_none hC hT _
  -- (i) substituted polynomials
  have hsub : ∀ f : SZ, χ (substTQ Q f) = QC.sigmaH QM.T Q f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [substTQ, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hχC, QC.sigmaH_apply, substLaurent,
        MvPolynomial.aeval_C]
      rfl
    | add p q hp hq =>
      have e : substTQ Q (p + q) = substTQ Q p + substTQ Q q := by unfold substTQ; exact map_add _ _ _
      rw [e, map_add, map_add, hp, hq]
    | mul_X p o hp =>
      have e : substTQ Q (p * MvPolynomial.X o) = substTQ Q p * substTQ Q (MvPolynomial.X o) := by
        unfold substTQ; exact map_mul _ _ _
      have hX : χ (substTQ Q (MvPolynomial.X o)) = QC.sigmaH QM.T Q (MvPolynomial.X o) := by
        cases o with
        | none =>
          rw [QC2.sigmaH_none, substTQ, MvPolynomial.aeval_X]
          simp only [Option.elim, map_pow, hχnone, LaurentPolynomial.T_pow, mul_one]
        | some a =>
          rw [QC2.sigmaH_some, substTQ, MvPolynomial.aeval_X]
          simp only [Option.elim, hχsome]
      rw [e, map_mul, map_mul, hp, hX]
  have hconst : ∀ c : ℂ, θ (algebraMap ℂ (Trio.KT m₁ m₂ m₃) c) =
      algebraMap Lp FTT (LaurentPolynomial.C (algebraMap ℂ _ c)) := by
    intro c
    have : algebraMap ℂ (Trio.KT m₁ m₂ m₃) c = algebraMap SZ (Trio.KT m₁ m₂ m₃) (MvPolynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply ℂ SZ (Trio.KT m₁ m₂ m₃), MvPolynomial.algebraMap_eq]
    rw [this, hθ, hχC]
  have hvarT : θ (Trio.varT) = algebraMap Lp FTT (LaurentPolynomial.T 1) := by
    rw [Trio.varT, genPt, hθ, hχnone]
  have hvarTz : ∀ u : ℤ, θ (Trio.varT ^ u) = algebraMap Lp FTT (LaurentPolynomial.T u) := by
    intro u; rw [map_zpow₀, hvarT, alg_T_zpow]
  have hvarX : ∀ a, θ (Trio.varX a) = algebraMap Lp FTT (QC2.gvec QM Q QC2.pvec a) := by
    intro a; rw [Trio.varX, genPt, hθ, hχsome]
  -- (ii) the matrix `G` and `p`
  have hGmat : ∀ a' a, θ (QM.T.Gmat Q (fun _ => true) a' a) = algebraMap Lp FTT (gLaurent QM.T Q a' a) := by
    intro a' a
    unfold Trio.Gmat gLaurent
    split_ifs
    · rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [RingHom.map_mul, RingHom.map_mul, hconst, hvarTz]
    · rw [map_zero, map_zero]
  have hp : ∀ a', θ (QM.T.pOfX Q (fun _ => true) a') =
      algebraMap Lp FTT (LaurentPolynomial.C (QC2.pvec a')) := by
    set w : Idx m₁ m₂ m₃ → FTT := fun a' => θ (QM.T.pOfX Q (fun _ => true) a') -
      algebraMap Lp FTT (LaurentPolynomial.C (QC2.pvec a')) with hw
    have hmul : ((QBun.Gm QM Q).map (algebraMap Lp FTT)).transpose.mulVec w = 0 := by
      funext a
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, QBun.Gm, Matrix.of_apply,
        Pi.zero_apply, hw, mul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have h1 := congrArg θ (QD3.gmat_pOfX QM Q hG a)
      rw [map_sum, hvarX] at h1
      simp only [map_mul, hGmat] at h1
      rw [h1, QC2.gvec, map_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [map_mul]; ring
    have hdetG : ((QBun.Gm QM Q).map (algebraMap Lp FTT)).transpose.det ≠ 0 := by
      rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      have e : QBun.Gm QM Q = (g0 QM.T Q).map jmap := by
        ext a' a; simp only [QBun.Gm, Matrix.of_apply, Matrix.map_apply, jmap_g0]
      rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      intro h
      have h2 := (IsFractionRing.injective Lp FTT) (h.trans (map_zero _).symm)
      have hji : Function.Injective (jmap (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
        intro x y hxy
        ext n
        have := congrArg (fun f : Lp => f.coeff n) hxy
        simp only [BridgeCore.j_coeff hC hT] at this
        exact (algebraMap ℂ (Fp m₁ m₂ m₃)).injective this
      exact hdet (hji (h2.trans (map_zero _).symm))
    have hw0 := Matrix.eq_zero_of_mulVec_eq_zero hdetG hmul
    intro a'
    have := congrFun hw0 a'
    simpa [hw, sub_eq_zero] using this
  have haev : ∀ q : MvPolynomial (Idx m₁ m₂ m₃) ℂ, θ (MvPolynomial.aeval (QM.T.pOfX Q (fun _ => true)) q) =
      algebraMap Lp FTT (LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃) q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, hconst,
        IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃)]
      rfl
    | add p q hp' hq' => simp only [map_add, hp', hq']
    | mul_X p a hp' =>
      simp only [map_mul, MvPolynomial.aeval_X, hp', hp, QC2.pvec]
  refine ⟨θ, fun f => by rw [hθ, hsub], fun lo hi c a => ?_⟩
  simp only [fieldXRange, map_sum, map_mul, haev, hvarTz]

/-- **F1** -/
theorem transfer : TransferStmt := fun QM Q _ hG => transfer_aux QM Q hG

end Circle.QSect
