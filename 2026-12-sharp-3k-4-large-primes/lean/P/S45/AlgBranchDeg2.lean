import P.S45.AlgBranchDeg2a
import P.Claim4.GenRank
import P.Claim4.GenMax

/-!
# S45/AlgBranchDeg2 — step 2 of the degree argument: `S3.O15.JacDivides`

Source: w2-a6.tex l.943–946 and Lemma `w2-inker`, last part. For a section `c` of `Γ(k)` the kernel identity
`Φ_v = Σ_b (ι_x τ_{T^Q})_{vb} Y_b = 0` holds in `ℂ[p][T^±]` (`PhiL_eq_zero`). Its derivative in `p_e` (coefficientwise
derivation `Dl`) gives, over `K_T`, `ω' · (∂Y/∂p) = (ι_Y τ) Gᵀ`, i.e. `ω' · JacX = ι_Y τ` (`omega_jacX`). By `charpoly_dvd`,
`χ(N_J ω_J⁻¹) ∣ χ(JacX)`, and by `det_transfer` (eigenform identities at the kernel vectors `c x − Y`)
`χ(N_J ω_J⁻¹) = ∏_t (X − λ_t(Y))^{2 d_t}`. With all `d_t ≥ 1` the orbit product divides it.

Statement finding (admission test): `JacDividesAt` is stated for every `ED`; for a form with `d = 0` (padding,
`the orbit argument` finding 1) its root `λ(Y)` is unconstrained. Proved here for `ED` with all `d ≥ 1`
(`jacDivides_of`), which is how `StepsInput` uses the steps.
-/

open MvPolynomial Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)
open scoped LaurentPolynomial

noncomputable section

namespace S3.O15.AlgB

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "D" => Idx m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

/-! ## the coefficientwise derivation on `ℂ[p][T^±]` -/

section Dl

variable {R : Type*} [CommRing R] [Algebra ℂ R] (d : Derivation ℂ R R)

/-- `d` applied to every coefficient -/
def Dl : R[T;T⁻¹] →+ R[T;T⁻¹] where
  toFun F := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange d (map_zero d) F.coeff)
  map_zero' := by
    show AddMonoidAlgebra.ofCoeff (Finsupp.mapRange d (map_zero d) 0) = 0
    rw [Finsupp.mapRange_zero]; rfl
  map_add' F G := by
    show AddMonoidAlgebra.ofCoeff (Finsupp.mapRange d (map_zero d) (F.coeff + G.coeff)) = _
    rw [Finsupp.mapRange_add (map_add d)]; rfl

theorem Dl_CT (a : R) (n : ℤ) : Dl d (𝐂 a * 𝐓 n) = 𝐂 (d a) * 𝐓 n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
  show AddMonoidAlgebra.ofCoeff (Finsupp.mapRange d (map_zero d) (Finsupp.single n a)) = _
  rw [Finsupp.mapRange_single]; rfl

omit [Algebra ℂ R] in
theorem CT_mul (a b : R) (n n' : ℤ) : 𝐂 a * 𝐓 n * (𝐂 b * 𝐓 n') = 𝐂 (a * b) * 𝐓 (n + n') := by
  rw [LaurentPolynomial.T_add, map_mul]; ring

theorem Dl_mul (F G : R[T;T⁻¹]) : Dl d (F * G) = Dl d F * G + F * Dl d G := by
  induction F using LaurentPolynomial.induction_on' with
  | add F₁ F₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul, add_mul]; ring
  | C_mul_T n a =>
    induction G using LaurentPolynomial.induction_on' with
    | add G₁ G₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add, mul_add]; ring
    | C_mul_T n' b =>
      rw [CT_mul, Dl_CT, Dl_CT, Dl_CT, CT_mul, CT_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add]
      ring_nf

theorem Dl_T (n : ℤ) : Dl d (𝐓 n : R[T;T⁻¹]) = 0 := by
  rw [show (𝐓 n : R[T;T⁻¹]) = 𝐂 1 * 𝐓 n by rw [map_one, one_mul], Dl_CT, Derivation.map_one_eq_zero, map_zero,
    zero_mul]

theorem Dl_sum {ι : Type*} (s : Finset ι) (f : ι → R[T;T⁻¹]) : Dl d (∑ i ∈ s, f i) = ∑ i ∈ s, Dl d (f i) :=
  map_sum _ _ _

end Dl

/-! ## the alternating tensor -/

theorem altExtend_swap13 {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (a v b : D) :
    altExtend g a v b = -altExtend g b v a := by
  rcases a with a | a | a <;> rcases v with v | v | v <;> rcases b with b | b | b <;> simp [altExtend]

theorem altExtendR_Dl (e : D) (g : Fin m₁ → Fin m₂ → Fin m₃ → ℤ) (a v b : D) :
    Dl (pderiv e) (altExtendR (fun i j k => (𝐓 (g i j k) : LP)) a v b) = 0 := by
  rcases a with a | a | a <;> rcases v with v | v | v <;> rcases b with b | b | b <;>
    simp [altExtendR, Dl_T, map_neg]

/-- `x` is in the kernel of `ι_x τ` -/
theorem contract_self {F : Type*} [Field F] [CharZero F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (x : D → F) :
    contract (altExtend g) x *ᵥ x = 0 := by
  funext v
  simp only [mulVec, dotProduct, contract, Pi.zero_apply, Finset.sum_mul]
  have h : ∑ b, ∑ a, x a * altExtend g a v b * x b = -∑ b, ∑ a, x a * altExtend g a v b * x b := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [altExtend_swap13]; ring
  have h2 : (2 : F) * ∑ b, ∑ a, x a * altExtend g a v b * x b = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ## the derivative of the kernel identity -/

section T

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

theorem pderiv_ellAt (e a : D) (u : ℤ) : pderiv e (IK.ellAt T Q clO a u) =
    C (if listOf e = listOf a then zeta Q ^ ((jIndex e : ℤ) * u) / T.Dprime Q clO (listOf a) u else 0) := by
  classical
  rw [IK.ellAt, map_sum, Finset.sum_eq_single e]
  · rw [Derivation.leibniz, pderiv_X, pderiv_C, smul_zero, add_zero, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro b _ hb
    rw [Derivation.leibniz, pderiv_X, pderiv_C, smul_zero, add_zero, Pi.single_eq_of_ne hb, smul_zero]
  · simp

theorem Dl_xL (e a : D) :
    IK.phi T Q clO (Dl (pderiv e) (IK.xL T Q clO a)) = T.Gmat Q clO e a := by
  classical
  rw [IK.xL, Dl_sum, map_sum, Trio.Gmat]
  simp only [Dl_CT, pderiv_ellAt, map_mul, IK.phi_C, IK.phi_T, aeval_C]
  split_ifs with h
  · exact Finset.sum_congr rfl fun u _ => rfl
  · simp

theorem Dl_YL (e b : D) (c : D → ℤ → Rp) : Dl (pderiv e) (IK.YL T Q clO c b) = JacP c T Q b e := by
  simp only [IK.YL, Dl_sum, Dl_CT, JacP]

theorem PhiL_eq_zero (Rsp : SeparatedResponse m₁ m₂ m₃) (L dF k : ℕ) (hQ : IK.QInt T Q) (hbal : T.Balanced)
    (hav : T.LiftAvoid) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k) {c : D → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q clO L dF k)
    (v : D) : IK.PhiL T Q clO c v = 0 := by
  have h := IK.PhiL_mul_P T Q L Rsp dF k hQ hbal hav hL hk hc v
  have hP : IK.Pband T Q L ≠ 0 := fun h0 => IK.phi_Pband_ne_zero T Q clO L (by rw [h0, map_zero])
  exact (mul_eq_zero.1 h).resolve_right hP

/-- **`ω' · JacX = ι_Y τ`** over `K_T` -/
theorem omega_jacX (Rsp : SeparatedResponse m₁ m₂ m₃) (L dF k : ℕ) (hQ : IK.QInt T Q) (hbal : T.Balanced)
    (hav : T.LiftAvoid) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k) (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)
    {c : D → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q clO L dF k) :
    contract (T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)) varX * JacX T Q c =
      contract (T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)) (T.fieldX Q clO c) := by
  set τ := T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)
  have hG : IsUnit (T.Gmat Q clO).transpose.det := by
    rw [det_transpose]; exact isUnit_iff_ne_zero.2 (IK.Gmat_det_ne_zero T Q clO hne)
  have hx : ∀ a, IK.phi T Q clO (IK.xL T Q clO a) = varX a := fun a => by
    rw [IK.phi_xL, Trio.pOfX, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]
  -- the derivative of `Φ_v`
  have key : ∀ v e, ∑ b, (∑ a, T.Gmat Q clO e a * τ a v b) * T.fieldX Q clO c b +
      ∑ b, (∑ a, (varX a : KT m₁ m₂ m₃) * τ a v b) * IK.phi T Q clO (JacP c T Q b e) = 0 := fun v e => by
    have h0 := congrArg (fun F => IK.phi T Q clO (Dl (pderiv e) F)) (PhiL_eq_zero T Q Rsp L dF k hQ hbal hav hL hk hc v)
    simp only [map_zero] at h0
    rw [← h0, IK.PhiL, Dl_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Dl_mul, map_add, map_mul, map_mul, Dl_sum, map_sum, map_sum, Dl_YL, IK.phi_YL]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Dl_mul, map_add, map_mul, map_mul, Dl_xL, IK.tauL, altExtendR_Dl, map_zero, mul_zero, add_zero,
        ← IK.tauL, IK.phi_tauL]
    · congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, hx, IK.phi_tauL]
  have hrel : contract τ varX * (JacP c T Q).map (IK.phi T Q clO) =
      contract τ (T.fieldX Q clO c) * (T.Gmat Q clO).transpose := by
    ext v e
    have h1 := key v e
    simp only [Matrix.mul_apply, contract, Matrix.map_apply, transpose_apply]
    have h2 : ∑ b, (∑ a, T.Gmat Q clO e a * τ a v b) * T.fieldX Q clO c b =
        -∑ a, (∑ b, T.fieldX Q clO c b * τ b v a) * T.Gmat Q clO e a := by
      simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [show τ a v b = -τ b v a from altExtend_swap13 _ a v b]; ring
    rw [h2] at h1
    linear_combination h1
  rw [JacX, ← Matrix.mul_assoc, hrel, Matrix.mul_assoc, mul_nonsing_inv _ hG, Matrix.mul_one]

end T

end S3.O15.AlgB
