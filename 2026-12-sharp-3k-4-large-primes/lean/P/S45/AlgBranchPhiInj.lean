import P.S45.AlgBranchDeg3

/-!
# S45/AlgBranchPhiInj — `φ : ℂ[p][T^±] → K_T` is injective

`Orb.phi_injective_homog` gives it for Laurent polynomials whose coefficients are homogeneous of one degree. Here in
general: split `F = Σ_D F_D` into coefficientwise homogeneous components; `ιK (θh F_D) = d^D φ(F_D)` (`d = det Gᵀ`), so
`d^N φ(F) = ιK(Σ_D κ(det G)^{N−D} θh F_D)`; `θh` keeps the degree, so `φ(F) = 0` forces every `θh F_D = 0`, hence `F_D = 0`.
-/

open MvPolynomial Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)
open scoped LaurentPolynomial

noncomputable section

namespace S3.O15.AlgB

variable {m₁ m₂ m₃ : ℕ}

local notation "D" => Idx m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

/-- every coefficient is homogeneous of degree `n` -/
def CH (F : LP) (n : ℕ) : Prop := ∀ u, (F.coeff u).IsHomogeneous n

theorem isHom_sum {r : Rp} {n : ℕ} (hr : r.IsHomogeneous n) : ∀ m ∈ r.support, ∑ i, m i = n := fun m hm => by
  rw [hr.degree_eq_sum_deg_support hm]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi).symm

theorem CH_zero (n : ℕ) : CH (0 : LP) n := fun _ => isHomogeneous_zero _ _ _

theorem CH_add {F G : LP} {n : ℕ} (hF : CH F n) (hG : CH G n) : CH (F + G) n := fun u => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact (hF u).add (hG u)

theorem CH_sum {ι : Type*} (s : Finset ι) (f : ι → LP) {n : ℕ} (h : ∀ i ∈ s, CH (f i) n) : CH (∑ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CH_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact CH_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CH_CT {r : Rp} {n : ℕ} (hr : r.IsHomogeneous n) (u : ℤ) : CH (𝐂 r * 𝐓 u) n := fun w => by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact hr
  · exact isHomogeneous_zero _ _ _

theorem CH_C {r : Rp} {n : ℕ} (hr : r.IsHomogeneous n) : CH (𝐂 r) n := by
  rw [show (𝐂 r : LP) = 𝐂 r * 𝐓 0 by rw [LaurentPolynomial.T_zero, mul_one]]; exact CH_CT hr 0

theorem CH_T (u : ℤ) : CH (𝐓 u : LP) 0 := by
  rw [show (𝐓 u : LP) = 𝐂 1 * 𝐓 u by rw [map_one, one_mul]]; exact CH_CT (isHomogeneous_one _ _) u

theorem CH_expand {F : LP} {n : ℕ} (hF : CH F n) :
    F = ∑ u ∈ F.coeff.support, 𝐂 (F.coeff u) * 𝐓 u :=
  Orb.eq_sum_coeff F _ fun e he => Finsupp.mem_support_iff.2 he

theorem CH_mul {F G : LP} {n n' : ℕ} (hF : CH F n) (hG : CH G n') : CH (F * G) (n + n') := by
  rw [CH_expand hF, CH_expand hG, Finset.sum_mul_sum]
  refine CH_sum _ _ fun u _ => CH_sum _ _ fun v _ => ?_
  rw [CT_mul]
  exact CH_CT ((hF u).mul (hG v)) _

theorem CH_one : CH (1 : LP) 0 := by
  rw [show (1 : LP) = 𝐂 1 * 𝐓 0 by simp]; exact CH_CT (isHomogeneous_one _ _) 0

theorem CH_pow {F : LP} {n : ℕ} (hF : CH F n) (k : ℕ) : CH (F ^ k) (n * k) := by
  induction k with
  | zero => simpa using CH_one
  | succ k ih => rw [pow_succ, mul_add, mul_one]; exact CH_mul ih hF

theorem CH_κ (y : LaurentPolynomial ℂ) : CH (Orb.κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) y) 0 := by
  induction y using LaurentPolynomial.induction_on' with
  | add F G hF hG => rw [map_add]; exact CH_add hF hG
  | C_mul_T n a =>
    rw [map_mul, Orb.κ, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, Orb.unitT_zpow]
    rw [show Orb.ιL a = 𝐂 (C a) from rfl]
    exact CH_CT (isHomogeneous_C _ _) n

section T

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)

theorem CH_θc {r : Rp} {n : ℕ} (hr : r.IsHomogeneous n) : CH (Orb.θc T Q clO r) n := by
  classical
  have hlin : ∀ b, CH (∑ b', Orb.κ (Orb.adj0 T Q clO b b') * 𝐂 (X b')) 1 := fun b =>
    CH_sum _ _ fun b' _ => by
      have := CH_mul (CH_κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (Orb.adj0 T Q clO b b'))
        (CH_C (isHomogeneous_X ℂ b'))
      rwa [zero_add] at this
  rw [r.as_sum, map_sum]
  refine CH_sum _ _ fun m hm => ?_
  rw [Orb.θc, coe_eval₂Hom, eval₂_monomial]
  have h1 := hr (mem_support_iff.1 hm)
  have h2 : CH (Orb.ιL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (r.coeff m)) 0 := by
    rw [show Orb.ιL (r.coeff m) = 𝐂 (C (r.coeff m)) * 𝐓 0 by simp [Orb.ιL]]
    exact CH_CT (isHomogeneous_C _ _) 0
  have h3 : CH (m.prod fun b k => (∑ b', Orb.κ (Orb.adj0 T Q clO b b') * 𝐂 (X b')) ^ k) n := by
    rw [Finsupp.prod, ← h1, Finsupp.weight_apply, Finsupp.sum]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    rw [show ∑ i ∈ m.support, m i = ∑ i ∈ m.support, 1 * m i by simp]
    induction m.support using Finset.induction_on with
    | empty => simpa using CH_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact CH_mul (CH_pow (hlin a) _) ih
  have := CH_mul h2 h3
  rwa [zero_add] at this

theorem CH_θh {F : LP} {n : ℕ} (hF : CH F n) : CH (Orb.θh T Q clO F) n := by
  rw [CH_expand hF, map_sum]
  refine CH_sum _ _ fun u _ => ?_
  rw [map_mul, Orb.θh_C, Orb.θh_T]
  have := CH_mul (CH_θc T Q (hF u)) (CH_T u)
  rwa [add_zero] at this

/-- the homogeneous components of distinct degrees of a vanishing sum vanish -/
theorem CH_sum_eq_zero (N : ℕ) (G : ℕ → LP) (hG : ∀ n, CH (G n) n) (h0 : ∑ n ∈ Finset.range N, G n = 0) :
    ∀ n ∈ Finset.range N, G n = 0 := by
  intro n hn
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun u => ?_)
  have h1 := congrArg (fun F : LP => homogeneousComponent n (F.coeff u)) h0
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_sum,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, map_zero] at h1
  rw [Finset.sum_eq_single n, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (hG n u)),
    if_pos rfl] at h1
  · rw [h1]; rfl
  · intro b _ hb
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (hG b u)), if_neg (Ne.symm hb)]
  · intro h; exact absurd hn h

/-- the coefficientwise homogeneous component of degree `n` -/
def Fh (F : LP) (n : ℕ) : LP := ∑ u ∈ F.coeff.support, 𝐂 (homogeneousComponent n (F.coeff u)) * 𝐓 u

theorem CH_Fh (F : LP) (n : ℕ) : CH (Fh F n) n :=
  CH_sum _ _ fun _ _ => CH_CT (homogeneousComponent_isHomogeneous _ _) _

theorem sum_Fh (F : LP) : ∃ N, F = ∑ n ∈ Finset.range N, Fh F n := by
  refine ⟨F.coeff.support.sup (fun u => (F.coeff u).totalDegree) + 1, ?_⟩
  conv_lhs => rw [Orb.eq_sum_coeff F F.coeff.support fun e he => Finsupp.mem_support_iff.2 he]
  simp only [Fh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← Finset.sum_mul, ← map_sum]
  congr 2
  have hle : (F.coeff u).totalDegree + 1 ≤ F.coeff.support.sup (fun u => (F.coeff u).totalDegree) + 1 :=
    Nat.succ_le_succ (Finset.le_sup (f := fun u => (F.coeff u).totalDegree) hu)
  rw [← Finset.sum_range_add_sum_Ico _ hle, sum_homogeneousComponent, Finset.sum_eq_zero, add_zero]
  intro i hi
  exact homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_Ico] at hi; omega)

include hne in
theorem ιK_θh {F : LP} {n : ℕ} (hF : CH F n) :
    Orb.ιK (Orb.θh T Q clO F) = (T.Gmat Q clO).transpose.det ^ n * IK.phi T Q clO F := by
  rw [CH_expand hF]
  simp only [map_sum, map_mul, Finset.mul_sum, Orb.θh_C, Orb.θh_T, Orb.ιK_T, IK.phi_C, IK.phi_T]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Orb.ιK_θc T Q clO hne _ n (isHom_sum (hF u))]
  ring

include hne in
/-- **`φ` is injective** -/
theorem phi_injective : Function.Injective (IK.phi T Q clO) := by
  rw [injective_iff_map_eq_zero]
  intro F h0
  obtain ⟨N, hN⟩ := sum_Fh F
  have hd0 := Orb.det0_ne_zero T Q clO hne
  have hd : Orb.ιK (Orb.κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (Orb.det0 T Q clO)) = (T.Gmat Q clO).transpose.det := by
    rw [← RingHom.comp_apply, Orb.ιK_κ]; exact Orb.evT_det0 T Q clO
  have h1 : Orb.ιK (∑ n ∈ Finset.range N, Orb.κ (Orb.det0 T Q clO) ^ (N - n) * Orb.θh T Q clO (Fh F n)) = 0 := by
    rw [map_sum]
    have h2 : ∀ n ∈ Finset.range N, Orb.ιK (Orb.κ (Orb.det0 T Q clO) ^ (N - n) * Orb.θh T Q clO (Fh F n)) =
        (T.Gmat Q clO).transpose.det ^ N * IK.phi T Q clO (Fh F n) := fun n hn => by
      rw [map_mul, map_pow, hd, ιK_θh T Q hne (CH_Fh F n), ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Finset.mem_range.1 hn).le]
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← map_sum, ← hN, h0, mul_zero]
  have h3 := Orb.ιK_injective (h1.trans (map_zero _).symm)
  have h4 := CH_sum_eq_zero N _ (fun n => by
    have := CH_mul (CH_pow (CH_κ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (Orb.det0 T Q clO)) (N - n)) (CH_θh T Q (CH_Fh F n))
    rwa [zero_mul, zero_add] at this) h3
  rw [hN]
  refine Finset.sum_eq_zero fun n hn => ?_
  have h5 := h4 n hn
  have h6 : Orb.θh T Q clO (Fh F n) = 0 := (mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ hd0)
  have h7 : Orb.ψh T Q clO (Orb.θh T Q clO (Fh F n)) = Orb.κ (Orb.det0 T Q clO) ^ n * Fh F n := by
    conv_lhs => rw [CH_expand (CH_Fh F n)]
    conv_rhs => rw [CH_expand (CH_Fh F n)]
    simp only [map_sum, map_mul, Finset.mul_sum, Orb.θh_C, Orb.ψh_T, Orb.θh_T]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Orb.ψh_θc T Q clO _ n (isHom_sum (CH_Fh F n u))]
    ring
  rw [h6, map_zero] at h7
  exact (mul_eq_zero.1 h7.symm).resolve_left (pow_ne_zero _ hd0)

end T

end S3.O15.AlgB
