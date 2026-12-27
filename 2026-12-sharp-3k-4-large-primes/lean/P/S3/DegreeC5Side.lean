import P.S3.DegreeC5
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# S3/DegreeC5Side — the local frame at `T = 0` and `T = ∞` for step 5 (w2-a6 l.942–944)

One "side" is a sign `ε = ±1` and a digit `ρ a` of every arc with `ε (u − ρ a) ≥ 0` on the digits of `a`
(`ε = 1`, `ρ` = first digit: `T = 0`; `ε = −1`, `ρ` = last digit: `T = ∞`). The local ring is `A = ℂ[p][s]`,
mapped to `K_T` by `θ : s ↦ T^ε`, `p ↦ (Gᵀ)⁻¹ x`.

Proved here (compiles, standard axioms):
* `jS` (`s ↦ T^ε`, `A → ℂ[p][T^±]`): coefficients (`jS_coeff_mul`, `jS_coeff_nonneg`), injective;
* the factorisations `Gᵀ = diag(T^{ρ a}) · θ(g)` (`Gt_factor`) and
  `φ(∂Y/∂p) = T^{εκ} · diag(T^{ρ a}) · θ(n)` for a section with `κ ≤ ε (u − ρ a)` on its support (`JacP_factor`);
* `conj_eq`: `diag(T^ρ) · θ(n · adj g) = (w • JacX) · diag(T^ρ)`, `w = T^{−εκ} θ(det g)`;
* `root_scaled`: if `μ` is a root of `χ(JacX)` then `w μ` is a root of `χ(n · adj g)` (a monic polynomial over `A`).
-/

open Finset Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)

noncomputable section

namespace S3.O15.C5

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "AA" => Polynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "KTT" => Trio.KT m₁ m₂ m₃
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

/-! ## `s ↦ T^ε` -/

/-- `ℂ[p][s] → ℂ[p][T^±]`, `s ↦ T^ε` -/
def jS (ε : ℤ) : AA →+* LP := Polynomial.eval₂RingHom (𝐂 : Rp →+* LP) (𝐓 ε)

theorem jS_C (ε : ℤ) (r : Rp) : jS ε (Polynomial.C r) = 𝐂 r := by
  rw [jS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

theorem jS_X_pow (ε : ℤ) (n : ℕ) : jS ε (Polynomial.X ^ n : AA) = 𝐓 ((n : ℤ) * ε) := by
  rw [map_pow, jS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, LaurentPolynomial.T_pow]

theorem coeff_C_mul_T (r : Rp) (m e : ℤ) : (𝐂 r * 𝐓 m : LP).coeff e = if m = e then r else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

theorem jS_coeff (ε : ℤ) (h : AA) (e : ℤ) :
    (jS ε h).coeff e = ∑ n ∈ h.support, if (n : ℤ) * ε = e then h.coeff n else 0 := by
  rw [jS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply']
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [LaurentPolynomial.T_pow, coeff_C_mul_T]

theorem eps_cancel {ε : ℤ} (hε : ε * ε = 1) {a b : ℤ} (h : a * ε = b * ε) : a = b := by
  have := congrArg (· * ε) h
  simp only [mul_assoc, hε, mul_one] at this
  exact this

/-- the coefficient of `T^{εn}` in `jS h` is the coefficient of `s^n` in `h` -/
theorem jS_coeff_mul {ε : ℤ} (hε : ε * ε = 1) (h : AA) (n : ℕ) : (jS ε h).coeff ((n : ℤ) * ε) = h.coeff n := by
  rw [jS_coeff]
  by_cases hn : n ∈ h.support
  · rw [Finset.sum_eq_single n, if_pos rfl]
    · intro n' _ hne
      rw [if_neg fun hc => hne (by exact_mod_cast eps_cancel hε hc)]
    · intro h'; exact absurd hn h'
  · rw [Polynomial.notMem_support_iff.1 hn]
    refine Finset.sum_eq_zero fun n' hn' => ?_
    split_ifs with hc
    · have : n' = n := by exact_mod_cast eps_cancel hε hc
      exact absurd (this ▸ hn') hn
    · rfl

/-- the exponents of `jS h` are on the side `ε e ≥ 0` -/
theorem jS_coeff_nonneg {ε : ℤ} (hε : ε * ε = 1) (h : AA) (e : ℤ) (he : (jS ε h).coeff e ≠ 0) : 0 ≤ ε * e := by
  rw [jS_coeff] at he
  obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hn' : (n : ℤ) * ε = e := by
    by_contra hc; exact hn (if_neg hc)
  have : ε * e = n := by rw [← hn']; linear_combination (n : ℤ) * hε
  rw [this]; exact Int.natCast_nonneg n

theorem jS_coeff_zero {ε : ℤ} (hε : ε * ε = 1) (h : AA) : (jS ε h).coeff 0 = h.coeff 0 := by
  have := jS_coeff_mul hε h 0
  simpa using this

theorem jS_injective {ε : ℤ} (hε : ε * ε = 1) : Function.Injective (jS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) ε) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  ext n
  rw [← jS_coeff_mul hε, hh]; rfl

/-! ## `θ : A → K_T` -/

section theta

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- `θ : ℂ[p][s] → K_T`, `s ↦ T^ε`, `p ↦ (Gᵀ)⁻¹ x` -/
def θ (ε : ℤ) : AA →+* KTT := (phiQ T Q).comp (jS ε)

theorem θ_C (ε : ℤ) (r : Rp) : θ T Q ε (Polynomial.C r) = MvPolynomial.aeval (T.pOfX Q clO) r := by
  rw [θ, RingHom.comp_apply, jS_C, IK.phi_C]

theorem θ_CC (ε : ℤ) (z : ℂ) : θ T Q ε (Polynomial.C (MvPolynomial.C z)) = algebraMap ℂ KTT z := by
  rw [θ_C, MvPolynomial.aeval_C]

theorem θ_X_pow (ε : ℤ) (n : ℕ) : θ T Q ε (Polynomial.X ^ n : AA) = (varT : KTT) ^ ((n : ℤ) * ε) := by
  rw [θ, RingHom.comp_apply, jS_X_pow, IK.phi_T]

/-- a side: `T = 0` (`ε = 1`, first digits) or `T = ∞` (`ε = −1`, last digits) -/
structure Side where
  ε : ℤ
  hε : ε * ε = 1
  ρ : Idx m₁ m₂ m₃ → ℤ
  mem : ∀ a, ρ a ∈ T.digitsOfArc Q clO a
  nonneg : ∀ a, ∀ u ∈ T.digitsOfArc Q clO a, 0 ≤ ε * (u - ρ a)

variable {T Q}
variable (S : Side T Q)

/-- `Gᵀ` with row `a` divided by `T^{ρ a}`, over `ℂ[p][s]` -/
def gS : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) AA := fun a b =>
  if listOf b = listOf a then
    ∑ u ∈ T.digitsOfArc Q clO a,
      Polynomial.C (MvPolynomial.C (zeta Q ^ ((jIndex b : ℤ) * u) / T.Dprime Q clO (listOf a) u)) *
        Polynomial.X ^ (S.ε * (u - S.ρ a)).toNat
  else 0

/-- `∂Y/∂p` with row `a` divided by `T^{ρ a} · T^{εκ}`, over `ℂ[p][s]` -/
def nS (κ : ℕ) (sec : Idx m₁ m₂ m₃ → ℤ → Rp) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) AA := fun a b =>
  ∑ u ∈ T.digitsOfArc Q clO a,
    Polynomial.C (MvPolynomial.pderiv b (sec a u)) * Polynomial.X ^ (S.ε * (u - S.ρ a) - κ).toNat

/-- `diag(T^{ρ a})` -/
def dS : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) KTT := diagonal fun a => (varT : KTT) ^ S.ρ a

theorem Gt_factor : (T.Gmat Q clO).transpose = dS S * (gS S).map (θ T Q S.ε) := by
  ext a b
  rw [dS, diagonal_mul, map_apply, transpose_apply]
  simp only [Trio.Gmat, gS]
  split_ifs with h
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [map_mul, θ_CC, θ_X_pow, mul_left_comm, ← zpow_add₀ IK.varT_ne_zero]
    congr 2
    rw [Int.toNat_of_nonneg (S.nonneg a u hu)]
    linear_combination (-(u - S.ρ a)) * S.hε
  · rw [map_zero, mul_zero]

theorem JacP_factor (κ : ℕ) (sec : Idx m₁ m₂ m₃ → ℤ → Rp)
    (htw : ∀ a, ∀ u ∈ T.digitsOfArc Q clO a, sec a u ≠ 0 → (κ : ℤ) ≤ S.ε * (u - S.ρ a)) :
    (JacP sec T Q).map (phiQ T Q) =
      ((varT : KTT) ^ ((κ : ℤ) * S.ε)) • (dS S * (nS S κ sec).map (θ T Q S.ε)) := by
  ext a b
  simp only [Matrix.smul_apply, dS, Matrix.diagonal_mul, Matrix.map_apply, JacP, nS, map_sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  by_cases h0 : sec a u = 0
  · simp [h0]
  · rw [map_mul, map_mul, IK.phi_C, IK.phi_T, θ_C, θ_X_pow]
    have e : (varT : KTT) ^ u = (varT : KTT) ^ ((κ : ℤ) * S.ε) * ((varT : KTT) ^ S.ρ a *
        (varT : KTT) ^ (((S.ε * (u - S.ρ a) - κ).toNat : ℤ) * S.ε)) := by
      rw [← zpow_add₀ IK.varT_ne_zero, ← zpow_add₀ IK.varT_ne_zero]
      congr 1
      rw [Int.toNat_of_nonneg (by have := htw a u hu h0; omega)]
      linear_combination (-(u - S.ρ a)) * S.hε
    rw [e]; ring

variable (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)

include hne in
/-- **the conjugated Jacobian is over the local ring**: `diag(T^ρ) · θ(n · adj g) = (w • JacX) · diag(T^ρ)` -/
theorem conj_eq (κ : ℕ) (sec : Idx m₁ m₂ m₃ → ℤ → Rp)
    (htw : ∀ a, ∀ u ∈ T.digitsOfArc Q clO a, sec a u ≠ 0 → (κ : ℤ) ≤ S.ε * (u - S.ρ a)) :
    dS S * (nS S κ sec * (gS S).adjugate).map (θ T Q S.ε) =
      (((varT : KTT) ^ (-((κ : ℤ) * S.ε)) * θ T Q S.ε (gS S).det) • JacX T Q sec) * dS S := by
  have hG : IsUnit (T.Gmat Q clO).transpose.det := by
    rw [det_transpose]; exact isUnit_iff_ne_zero.2 (IK.Gmat_det_ne_zero T Q clO hne)
  have h1 : JacX T Q sec * (T.Gmat Q clO).transpose = (JacP sec T Q).map (phiQ T Q) := by
    rw [JacX, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]
  have h2 : JacX T Q sec * dS S * (gS S).map (θ T Q S.ε) =
      ((varT : KTT) ^ ((κ : ℤ) * S.ε)) • (dS S * (nS S κ sec).map (θ T Q S.ε)) := by
    rw [Matrix.mul_assoc, ← Gt_factor, h1, JacP_factor S κ sec htw]
  have h3 : (gS S).map (θ T Q S.ε) * (gS S).adjugate.map (θ T Q S.ε) =
      θ T Q S.ε (gS S).det • (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) KTT) := by
    rw [← Matrix.map_mul, Matrix.mul_adjugate]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Matrix.map_apply, Matrix.smul_apply]
    · simp [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, hij]
  have h4 : θ T Q S.ε (gS S).det • (JacX T Q sec * dS S) =
      ((varT : KTT) ^ ((κ : ℤ) * S.ε)) • (dS S * (nS S κ sec * (gS S).adjugate).map (θ T Q S.ε)) := by
    have e1 : θ T Q S.ε (gS S).det • (JacX T Q sec * dS S) =
        JacX T Q sec * dS S * ((gS S).map (θ T Q S.ε) * (gS S).adjugate.map (θ T Q S.ε)) := by
      rw [h3, Matrix.mul_smul, Matrix.mul_one]
    rw [e1, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.map_mul]
  rw [Matrix.smul_mul, mul_smul, h4, smul_smul, ← zpow_add₀ IK.varT_ne_zero, neg_add_cancel, zpow_zero, one_smul]

include hne in
/-- a root of `χ(JacX)`, scaled by `w = T^{−εκ} θ(det g)`, is a root of `χ(n · adj g)` (monic over `ℂ[p][s]`) -/
theorem root_scaled (κ : ℕ) (sec : Idx m₁ m₂ m₃ → ℤ → Rp)
    (htw : ∀ a, ∀ u ∈ T.digitsOfArc Q clO a, sec a u ≠ 0 → (κ : ℤ) ≤ S.ε * (u - S.ρ a))
    {Ω : Type*} [Field Ω] (ι : KTT →+* Ω) (μ : Ω) (hμ : ((JacX T Q sec).charpoly.map ι).eval μ = 0) :
    ((nS S κ sec * (gS S).adjugate).charpoly.map (ι.comp (θ T Q S.ε))).eval
      (ι ((varT : KTT) ^ (-((κ : ℤ) * S.ε)) * θ T Q S.ε (gS S).det) * μ) = 0 := by
  set w := (varT : KTT) ^ (-((κ : ℤ) * S.ε)) * θ T Q S.ε (gS S).det
  set M := nS S κ sec * (gS S).adjugate
  have hsm : ((w • JacX T Q sec).map ι) = ι w • (JacX T Q sec).map ι := by
    ext i j; simp [Matrix.map_apply, Matrix.smul_apply]
  have hc : (dS S).map ι * M.map (ι.comp (θ T Q S.ε)) = ι w • (JacX T Q sec).map ι * (dS S).map ι := by
    have h0 : (dS S * M.map (θ T Q S.ε)).map ι = ((w • JacX T Q sec) * dS S).map ι := by
      rw [conj_eq S hne κ sec htw]
    rw [show (dS S * M.map (θ T Q S.ε)).map ι = (dS S).map ι * (M.map (θ T Q S.ε)).map ι from Matrix.map_mul,
      show ((w • JacX T Q sec) * dS S).map ι = (w • JacX T Q sec).map ι * (dS S).map ι from Matrix.map_mul,
      hsm, Matrix.map_map] at h0
    exact h0
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
  have hμ' : (scalar (Idx m₁ m₂ m₃) μ - (JacX T Q sec).map ι).det = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map]; exact hμ
  have hd : ((dS S).map ι).det ≠ 0 := by
    have : (dS S).map ι = diagonal fun a => ι ((varT : KTT) ^ S.ρ a) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [dS, Matrix.map_apply]
      · simp [dS, Matrix.map_apply, Matrix.diagonal_apply, hij]
    rw [this, det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun a _ => (map_ne_zero ι).2 (zpow_ne_zero _ IK.varT_ne_zero)
  have key : (dS S).map ι * (scalar (Idx m₁ m₂ m₃) (ι w * μ) - M.map (ι.comp (θ T Q S.ε))) =
      (ι w • (scalar (Idx m₁ m₂ m₃) μ - (JacX T Q sec).map ι)) * (dS S).map ι := by
    rw [Matrix.mul_sub, hc, smul_sub, Matrix.sub_mul, scalar_apply, scalar_apply, ← smul_one_eq_diagonal,
      ← smul_one_eq_diagonal, smul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  have hdet := congrArg Matrix.det key
  rw [det_mul, det_mul, det_smul, hμ', mul_zero, zero_mul] at hdet
  exact (mul_eq_zero.1 hdet).resolve_left hd

end theta

end S3.O15.C5
