import P.S3.PolarIIOmega1
import P.S3.PolarIIInputs
import P.S3.OrdRoots

/-!
# S3/PolarIIOmega2 — the inputs at `T = τ ≡ ζ^n` are integral with generic reduction

Source: w2-a6.tex, Lemma `lem:w2-inputs`(b), l.676–678 and l.717–725: near `T_n` the map `p ↦ (v, t)` is regular
and invertible at `T_n`. Here, in `Ω`: if `G_l(τ)ᵀ P_l = x_l` (`x = ι(x)`, the projected chart), then `P_l` is
integral and `P_l ≡ Λ_l(v, t)` for explicit linear forms `Λ_l = C⁻¹ b''` with an invertible complex matrix `C`
(rows of `G_l(ζ^n)ᵀ`, one row replaced by the derivative of the row sums) (`P_list`).
Method: the row sums of `G_l(τ)ᵀ` are `(τ − ζ^n) w₁` (Taylor), so replacing one row by `w₁` divides the
determinant by `τ − ζ^n`; with the simple zero of `Δ_l` (`Del_simple`) the new matrix has unit determinant.
-/

open MvPolynomial Circle Finset
open scoped Matrix

noncomputable section

namespace S3.PII

open PV PI

section generic

variable {K : Type*} [Field K] (A : ValuationSubring K)

theorem det_cong {n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix n n K)
    (hM : ∀ p q, A.valuation (M p q) ≤ 1) (hN : ∀ p q, A.valuation (N p q) ≤ 1)
    (h : ∀ p q, A.valuation (M p q - N p q) < 1) : A.valuation (M.det - N.det) < 1 := by
  let MA : Matrix n n A := fun p q => ⟨M p q, (A.valuation_le_one_iff _).1 (hM p q)⟩
  let NA : Matrix n n A := fun p q => ⟨N p q, (A.valuation_le_one_iff _).1 (hN p q)⟩
  have e1 : M.det = (A.subtype MA.det) := by rw [RingHom.map_det]; rfl
  have e2 : N.det = (A.subtype NA.det) := by rw [RingHom.map_det]; rfl
  have hr : (IsLocalRing.residue A).mapMatrix MA = (IsLocalRing.residue A).mapMatrix NA := by
    ext p q
    exact (res_eq_iff A (hM p q) (hN p q)).2 (h p q)
  have := congrArg Matrix.det hr
  rw [← RingHom.map_det, ← RingHom.map_det] at this
  have h1 := (res_eq_iff A (x := M.det) (y := N.det) (by rw [e1]; exact A.valuation_le_one _)
    (by rw [e2]; exact A.valuation_le_one _)).1
  apply h1
  simp only [res]
  convert this using 2 <;> apply Subtype.ext <;> simp [e1, e2]

end generic

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

local notation "Ωm" => Ω m₁ m₂ m₃
local notation "cΩ" => algebraMap ℂ (Ω m₁ m₂ m₃)
local notation "vΩ" => PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)

/-- the derivative of the row sums at `ζ^n` -/
def wd (n : ℕ) (l : Fin 3) (a' : Al m₁ m₂ m₃ l) : ℂ :=
  ∑ a : Al m₁ m₂ m₃ l, ∑ u ∈ T.digitsOfArc Q IK.cl a.1, gam T Q a'.1 a.1 u * ((u : ℂ) * (zeta Q ^ n) ^ (u - 1))

/-- the complex matrix `C` (rows `a`, columns `a'`) -/
def Cmat (n : ℕ) (l : Fin 3) (a₀ : Al m₁ m₂ m₃ l) : Matrix (Al m₁ m₂ m₃ l) (Al m₁ m₂ m₃ l) ℂ :=
  fun a a' => if a = a₀ then wd T Q n l a' else Gx T Q (zeta Q ^ n : ℂ) l a' a

/-- the right-hand side `b''` in `ℂ[v,t]` -/
def bvt (n : ℕ) (l : Fin 3) (a₀ : Al m₁ m₂ m₃ l) (a : Al m₁ m₂ m₃ l) : Rvt m₁ m₂ m₃ :=
  if a = a₀ then MvPolynomial.C ((Q : ℂ) * (zeta Q ^ n) ^ (Q - 1)) * X (Sum.inr l) else piV a.1

/-- the linear forms `Λ_l = C⁻¹ b''` -/
def LamL (n : ℕ) (l : Fin 3) (a₀ : Al m₁ m₂ m₃ l) (a : Al m₁ m₂ m₃ l) : Rvt m₁ m₂ m₃ :=
  ∑ a', MvPolynomial.C ((Cmat T Q n l a₀)⁻¹ a a') * bvt Q n l a₀ a'

theorem val_ψ_le' (g : Rvt m₁ m₂ m₃) : vΩ (ψ (algebraMap _ (Kvt m₁ m₂ m₃) g)) ≤ 1 := val_ψ_le _

theorem φ_xsE_le (a : Idx m₁ m₂ m₃) : vΩ (φ (xsE a)) ≤ 1 := by
  rw [φ_xsE]
  exact le_trans (Valuation.map_add _ _ _) (max_le (val_ψ_le _)
    (by rw [map_mul]; exact mul_le_one' val_s_lt.le (val_ψ_le _)))

theorem φ_xsE_cong (a : Idx m₁ m₂ m₃) : vΩ (φ (xsE a) - ψ (algebraMap _ (Kvt m₁ m₂ m₃) (piV a))) < 1 := by
  rw [φ_xsE, add_sub_cancel_left, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (val_ψ_le _)) val_s_lt

theorem ψ_CC (c : ℂ) : ψ (algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (MvPolynomial.C c)) = cΩ c := by
  rw [← ψ_C, IsScalarTower.algebraMap_apply ℂ (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃), MvPolynomial.algebraMap_eq]

section tau

theorem tau_val {n : ℕ} {τ : Ωm} (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1) : vΩ τ = 1 := val_eq_one_of_cong (val_cΩ_ne (pow_ne_zero _ zeta_ne_zero')) hτn

theorem Gx_int {n : ℕ} {τ : Ωm} (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1) (l : Fin 3) (a' a : Al m₁ m₂ m₃ l) : vΩ (Gx T Q τ l a' a) ≤ 1 := by
  unfold Gx
  refine Valuation.map_sum_le _ fun u _ => ?_
  rw [map_mul, map_zpow₀, tau_val Q hτn, one_zpow, mul_one]; exact val_algC _

theorem Gx_cong {n : ℕ} {τ : Ωm} (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1) (l : Fin 3) (a' a : Al m₁ m₂ m₃ l) :
    vΩ (Gx T Q τ l a' a - cΩ (Gx T Q (zeta Q ^ n : ℂ) l a' a)) < 1 := by
  simp only [Gx, map_sum, map_mul, Algebra.algebraMap_self, RingHom.id_apply, map_zpow₀, map_pow,
    ← Finset.sum_sub_distrib, ← mul_sub]
  refine Valuation.map_sum_lt _ one_ne_zero fun u _ => ?_
  obtain ⟨S, h1, -, h3⟩ := zpow_taylor (pow_ne_zero _ zeta_ne_zero') hτn u
  rw [← map_pow, h3, map_mul, map_mul]
  calc vΩ (cΩ (gam T Q a'.1 a.1 u)) * (vΩ (τ - cΩ (zeta Q ^ n)) * vΩ S)
      ≤ 1 * (vΩ (τ - cΩ (zeta Q ^ n)) * 1) := by gcongr; exact val_algC _
    _ < 1 := by rw [one_mul, mul_one]; exact hτn

/-- **row sums**: `Σ_a G_l(τ)_{a'a} = (τ − ζ^n) w₁(a')`, `w₁` integral, `w₁ ≡ wd` -/
theorem row_sums {n : ℕ} {τ : Ωm} (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1) {l : Fin 3}
    (hs : ∀ a' : Idx m₁ m₂ m₃, listOf a' = l → jIndex a' + n + 1 < (T.digitsOfList Q IK.cl l).card) :
    ∃ w₁ : Al m₁ m₂ m₃ l → Ωm, (∀ a', ∑ a : Al m₁ m₂ m₃ l, Gx T Q τ l a' a = (τ - cΩ (zeta Q ^ n)) * w₁ a') ∧
      (∀ a', vΩ (w₁ a') ≤ 1) ∧ ∀ a', vΩ (w₁ a' - cΩ (wd T Q n l a')) < 1 := by
  classical
  choose S hS1 hS2 hS3 using fun u : ℤ => zpow_taylor (pow_ne_zero _ zeta_ne_zero') hτn u
  refine ⟨fun a' => ∑ a : Al m₁ m₂ m₃ l, ∑ u ∈ T.digitsOfArc Q IK.cl a.1, cΩ (gam T Q a'.1 a.1 u) * S u, ?_, ?_, ?_⟩
  · intro a'
    have h0 := congrFun (Gx_mulVec_one T Q hs) a'
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at h0
    have h1 : ∑ a : Al m₁ m₂ m₃ l, Gx T Q τ l a' a =
        ∑ a : Al m₁ m₂ m₃ l, Gx T Q τ l a' a - cΩ (∑ a : Al m₁ m₂ m₃ l, Gx T Q (zeta Q ^ n : ℂ) l a' a) := by
      rw [h0, map_zero, sub_zero]
    rw [h1, map_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Gx, map_sum, map_mul, Algebra.algebraMap_self, RingHom.id_apply, map_zpow₀, map_pow,
      ← Finset.sum_sub_distrib, ← mul_sub, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← map_pow, hS3 u]; ring
  · intro a'
    beta_reduce
    refine Valuation.map_sum_le _ fun a _ => ?_
    refine Valuation.map_sum_le _ fun u _ => ?_
    show vΩ (cΩ (gam T Q a'.1 a.1 u) * S u) ≤ 1
    rw [Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))]
    exact mul_le_one' (val_algC _) (hS1 u)
  · intro a'
    beta_reduce
    rw [wd, map_sum, ← sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun a _ => ?_
    beta_reduce
    rw [map_sum, ← sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun u _ => ?_
    beta_reduce
    rw [(algebraMap ℂ Ωm).map_mul, ← mul_sub (cΩ (gam T Q a'.1 a.1 u)), Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))]
    calc vΩ (cΩ (gam T Q a'.1 a.1 u)) * vΩ (S u - cΩ ((u : ℂ) * (zeta Q ^ n) ^ (u - 1)))
        ≤ 1 * vΩ (S u - cΩ ((u : ℂ) * (zeta Q ^ n) ^ (u - 1))) := by gcongr; exact val_algC _
      _ < 1 := by rw [one_mul]; exact hS2 u

end tau

theorem tau_ne {n : ℕ} {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) : τ - cΩ (zeta Q ^ n) ≠ 0 := by
  intro h
  have h1 : τ = cΩ (zeta Q ^ n) := sub_eq_zero.1 h
  have h2 := hτ
  rw [h1, ← map_pow, ← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow, map_one] at h2
  exact sΩ_ne (by linear_combination -h2)

theorem sum_xsE {l : Fin 3} (a₀ : Al m₁ m₂ m₃ l) :
    φ (∑ a : Al m₁ m₂ m₃ l, xsE a.1) =
      sΩ * ψ (algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (X (Sum.inr l))) := by
  classical
  have e : ∑ a : Al m₁ m₂ m₃ l, polarSubE (X (some a.1) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) =
      (X none : Rst m₁ m₂ m₃) * rename some (X (Sum.inr l) : Rvt m₁ m₂ m₃) := by
    simp only [xsE_split]
    rw [← Finset.sum_subtype (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l) (p := fun a => listOf a = l)
      (by simp) (fun a => rename some (piV a) + X none * rename some (teP a))]
    rw [sum_add_distrib, ← map_sum, sum_piV, map_zero, zero_add, ← mul_sum, ← map_sum]
    congr 2
    rw [sum_congr rfl fun a ha => by rw [teP, (mem_filter.1 ha).2], ← mul_sum, ← map_sum, sum_eVec a₀.2, C_1,
      mul_one]
  have : ∑ a : Al m₁ m₂ m₃ l, xsE a.1 = algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃)
      ((X none : Rst m₁ m₂ m₃) * rename some (X (Sum.inr l) : Rvt m₁ m₂ m₃)) := by
    rw [← e, map_sum]; rfl
  rw [this, map_mul, map_mul, ψ_alg]

theorem poly_cong {n : ℕ} {τ : Ωm} (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1) (D : Polynomial ℂ) :
    vΩ (Polynomial.aeval τ D - cΩ (D.eval (zeta Q ^ n))) < 1 := by
  have hc : vΩ (cΩ (zeta Q ^ n)) = 1 := val_cΩ_ne (pow_ne_zero _ zeta_ne_zero')
  have hτv := tau_val Q hτn
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum, ← sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  beta_reduce
  rw [map_mul, map_pow, Algebra.smul_def, ← mul_sub (cΩ (D.coeff i)),
    Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_algC _)) (pow_cong hτv.le hc.le hτn i)

/-- **the inputs at `τ`**: integral, with reduction the linear forms `Λ_l` -/
theorem P_list (hne : ∀ a, (T.digitsOfArc Q IK.cl a).Nonempty) {n : ℕ} {l : Fin 3}
    (hn : n + Fintype.card (Al m₁ m₂ m₃ l) < (T.digitsOfList Q IK.cl l).card)
    (a₀ : Al m₁ m₂ m₃ l) {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1)
    (P : Al m₁ m₂ m₃ l → Ωm) (hP : ∀ a, ∑ a', Gx T Q τ l a' a * P a' = φ (xsE a.1)) :
    (∀ a, vΩ (P a) ≤ 1) ∧ (Cmat T Q n l a₀).det ≠ 0 ∧
      ∀ a, vΩ (P a - ψ (algebraMap _ (Kvt m₁ m₂ m₃) (LamL T Q n l a₀ a))) < 1 := by
  classical
  have hs : ∀ a' : Idx m₁ m₂ m₃, listOf a' = l → jIndex a' + n + 1 < (T.digitsOfList Q IK.cl l).card := by
    intro a' ha'
    have h1 : jIndex a' < Fintype.card (Al m₁ m₂ m₃ l) := jIndex_lt_card (⟨a', ha'⟩ : Al m₁ m₂ m₃ l)
    omega
  obtain ⟨w₁, hw, hw1, hw2⟩ := row_sums T Q hτn hs
  set c := cΩ (zeta Q ^ n)
  have hc : vΩ c = 1 := val_cΩ_ne (pow_ne_zero _ zeta_ne_zero')
  have hτv := tau_val Q hτn
  have hd : τ - c ≠ 0 := tau_ne Q hτ
  set A : Matrix (Al m₁ m₂ m₃ l) (Al m₁ m₂ m₃ l) Ωm := (Gx T Q τ l).transpose
  set At := A.updateRow a₀ w₁
  -- the determinant
  have hdetA : At.det * (τ - c) = (Gx T Q τ l).det := by
    have h1 : A.updateRow a₀ (∑ k, (1 : Ωm) • A k) = A.updateRow a₀ ((τ - c) • w₁) := by
      congr 1; funext a'
      simp only [Pi.smul_apply, one_smul, smul_eq_mul, A]
      refine (Finset.sum_apply a' _ _).trans ?_
      exact hw a'
    have h2 := Matrix.det_updateRow_sum A a₀ (fun _ => (1 : Ωm))
    rw [h1, Matrix.det_updateRow_smul, one_smul, Matrix.det_transpose] at h2
    rw [mul_comm, h2]
  obtain ⟨D', hDel, hD'⟩ := Del_simple T Q hne hn
  have hτ0 : τ ≠ 0 := fun h => by rw [h, map_zero] at hτv; exact zero_ne_one hτv
  have hdetAt : At.det = (∏ a : Al m₁ m₂ m₃ l, τ ^ Bd T Q a.1) * Polynomial.aeval τ D' := by
    have := hdetA
    rw [det_Gx T Q hτ0 l, hDel, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    apply mul_right_cancel₀ hd
    rw [this]; ring
  have hAtv : vΩ At.det = 1 := by
    rw [hdetAt, map_mul, map_prod, Finset.prod_eq_one fun a _ => by rw [map_zpow₀, hτv, one_zpow], one_mul]
    exact val_eq_one_of_cong (val_cΩ_ne hD') (poly_cong Q hτn D')
  have hAt0 : At.det ≠ 0 := fun h => by rw [h, map_zero] at hAtv; exact zero_ne_one hAtv
  have hAtint : ∀ a a', vΩ (At a a') ≤ 1 := by
    intro a a'
    by_cases ha : a = a₀
    · subst ha; simp only [At, Matrix.updateRow_self]; exact hw1 a'
    · simp only [At, Matrix.updateRow_ne ha, A, Matrix.transpose_apply]; exact Gx_int T Q hτn l a' a
  -- the system `At P = b`
  set H : Ωm := ∑ i ∈ range Q, τ ^ i * c ^ (Q - 1 - i)
  have hH : (τ - c) * H = sΩ := by
    rw [mul_comm, (Commute.all τ c).geom_sum₂_mul, hτ, ← map_pow, ← pow_mul, mul_comm, pow_mul, zeta_pow_self,
      one_pow, map_one, add_sub_cancel_left]
  set b : Al m₁ m₂ m₃ l → Ωm := fun a => if a = a₀ then H * ψ (algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (X (Sum.inr l)))
    else φ (xsE a.1)
  have hb : At *ᵥ P = b := by
    funext a
    by_cases ha : a = a₀
    · subst ha
      simp only [b, if_pos rfl, Matrix.mulVec, dotProduct, At, Matrix.updateRow_self]
      apply mul_left_cancel₀ hd
      rw [mul_sum, ← mul_assoc, hH]
      simp only [← mul_assoc, ← hw, sum_mul]
      rw [sum_comm]
      simp only [hP, ← map_sum]
      rw [sum_xsE a]
    · simp only [b, if_neg ha, Matrix.mulVec, dotProduct, At, Matrix.updateRow_ne ha, A, Matrix.transpose_apply]
      exact hP a
  have hbint : ∀ a, vΩ (b a) ≤ 1 := by
    intro a
    by_cases ha : a = a₀
    · simp only [b, if_pos ha, map_mul]
      exact mul_le_one' (geom_val hτv.le hc.le Q) (val_ψ_le _)
    · simp only [b, if_neg ha]; exact φ_xsE_le _
  -- `P = det⁻¹ adj(At) b`
  have hsolve : ∀ (δ : Al m₁ m₂ m₃ l → Ωm), δ = (At.det)⁻¹ • (At.adjugate *ᵥ (At *ᵥ δ)) := by
    intro δ
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      inv_mul_cancel₀ hAt0, one_smul]
  have hsmall : ∀ (δ : Al m₁ m₂ m₃ l → Ωm) (r : Ωm → Prop), (∀ a, vΩ ((At *ᵥ δ) a) ≤ 1) →
      ∀ a, vΩ (δ a) ≤ 1 := by
    intro δ _ h a
    rw [hsolve δ, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, hAtv, inv_one, one_mul]
    simp only [Matrix.mulVec, dotProduct]
    refine Valuation.map_sum_le _ fun a' _ => ?_
    rw [Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))]
    exact mul_le_one' (v_adj_le _ At hAtint a a') (h a')
  have hPint : ∀ a, vΩ (P a) ≤ 1 := hsmall P (fun _ => True) (by rw [hb]; exact hbint)
  have hsmall' : ∀ (δ : Al m₁ m₂ m₃ l → Ωm), (∀ a, vΩ ((At *ᵥ δ) a) < 1) → ∀ a, vΩ (δ a) < 1 := by
    intro δ h a
    rw [hsolve δ, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, hAtv, inv_one, one_mul]
    simp only [Matrix.mulVec, dotProduct]
    refine Valuation.map_sum_lt _ one_ne_zero fun a' _ => ?_
    beta_reduce
    rw [Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_adj_le _ At hAtint a a')) (h a')
  -- `At ≡ C`
  have hcong : ∀ a a', vΩ (At a a' - cΩ (Cmat T Q n l a₀ a a')) < 1 := by
    intro a a'
    by_cases ha : a = a₀
    · subst ha; simp only [At, Matrix.updateRow_self, Cmat, if_pos rfl]; exact hw2 a'
    · simp only [At, Matrix.updateRow_ne ha, Cmat, if_neg ha, A, Matrix.transpose_apply]
      exact Gx_cong T Q hτn l a' a
  have hCdet : (Cmat T Q n l a₀).det ≠ 0 := by
    have h1 := det_cong (V : ValuationSubring Ωm) At ((algebraMap ℂ Ωm).mapMatrix (Cmat T Q n l a₀)) hAtint
      (fun p q => val_algC _) hcong
    rw [← RingHom.map_det] at h1
    have h2 : vΩ (cΩ (Cmat T Q n l a₀).det) = 1 :=
      val_eq_one_of_cong hAtv (by rw [← neg_sub, Valuation.map_neg]; exact h1)
    intro h0; rw [h0, map_zero, map_zero] at h2; exact zero_ne_one h2
  refine ⟨hPint, hCdet, ?_⟩
  -- `C Λ = b''`
  have hCL : ∀ a, ∑ a', MvPolynomial.C (Cmat T Q n l a₀ a a') * LamL T Q n l a₀ a' = bvt Q n l a₀ a := by
    intro a
    simp only [LamL, mul_sum, ← mul_assoc, ← map_mul]
    rw [sum_comm]
    simp only [← sum_mul, ← map_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hCdet),
      Matrix.one_apply]
    rw [sum_eq_single a]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb), map_zero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  set Lψ : Al m₁ m₂ m₃ l → Ωm := fun a => ψ (algebraMap _ (Kvt m₁ m₂ m₃) (LamL T Q n l a₀ a))
  have hCLψ : ∀ a, ∑ a', cΩ (Cmat T Q n l a₀ a a') * Lψ a' = ψ (algebraMap _ (Kvt m₁ m₂ m₃) (bvt Q n l a₀ a)) := by
    intro a
    rw [← hCL a, map_sum, map_sum]
    refine sum_congr rfl fun a' _ => ?_
    rw [map_mul, map_mul, ψ_CC]
  have hbcong : ∀ a, vΩ (b a - ψ (algebraMap _ (Kvt m₁ m₂ m₃) (bvt Q n l a₀ a))) < 1 := by
    intro a
    by_cases ha : a = a₀
    · simp only [b, bvt, if_pos ha]
      rw [map_mul, map_mul, ψ_CC, ← sub_mul]
      refine lt_of_le_of_lt (le_of_eq (map_mul _ _ _)) ?_
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (val_ψ_le _)) ?_
      have e : cΩ ((Q : ℂ) * (zeta Q ^ n) ^ (Q - 1)) = ∑ i ∈ range Q, c ^ i * c ^ (Q - 1 - i) := by
        rw [sum_congr rfl fun i (hi : i ∈ range Q) => by
          rw [← pow_add, show i + (Q - 1 - i) = Q - 1 by have := mem_range.1 hi; omega]]
        simp [c, map_mul]
      rw [e, ← sum_sub_distrib]
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      beta_reduce
      rw [← sub_mul (τ ^ i), Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)), map_pow, hc, one_pow,
        mul_one]
      exact pow_cong hτv.le hc.le hτn i
    · simp only [b, bvt, if_neg ha]; exact φ_xsE_cong _
  intro a
  have key := hsmall' (fun a => P a - Lψ a) (by
    intro a
    have e : (At *ᵥ fun a => P a - Lψ a) a = (b a - ψ (algebraMap _ (Kvt m₁ m₂ m₃) (bvt Q n l a₀ a))) +
        ∑ a', (cΩ (Cmat T Q n l a₀ a a') - At a a') * Lψ a' := by
      show (At *ᵥ (P - Lψ)) a = _
      rw [← hCLψ a, Matrix.mulVec_sub, ← hb]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib]
      ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hbcong a) ?_)
    refine Valuation.map_sum_lt _ one_ne_zero fun a' _ => ?_
    beta_reduce
    rw [Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)), ← neg_sub, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (val_ψ_le _)) (hcong a a')) a
  exact key

end S3.PII
