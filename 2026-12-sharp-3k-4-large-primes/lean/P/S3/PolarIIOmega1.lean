import P.S3.PolarIIVal
import P.S3.PolarIIDesc

/-!
# S3/PolarIIOmega1 — the point `T_n` in the polar chart: a `Q`-th root of `z = 1 + s` near `ζ^n`

Source: w2-a6.tex, proof of Lemma `lem:w2-polar`(a), l.863–867: "as `z − 1` is a local parameter at `T_n`, this
lattice is the same for all `n ∈ 𝒮` after identifying the parameter `s`". Here, in `Ω` (algebraic closure of
`ℂ(s,v,t)`, valuation ring `V` of the spectral argument): a root `τ` of `τ^Q = 1 + s` with `τ ≡ ζ^n` (`exists_tau`); Taylor
congruences for Laurent monomials at `τ` (`zpow_taylor`); the field map `ε : ℂ(T,x) → Ω`, `T ↦ τ`, `x ↦ ι(x)`
(injective by the cyclic norm), with `ε ∘ psiQ = φ ∘ ι` (`eps_psiQ`).
-/

open MvPolynomial Circle Finset
open Circle.Trio (KT varT varX)

noncomputable section

namespace S3.PII

open PV PI S3.Orb

variable {m₁ m₂ m₃ : ℕ}

local notation "Ωm" => Ω m₁ m₂ m₃
local notation "cΩ" => algebraMap ℂ (Ω m₁ m₂ m₃)
local notation "vΩ" => PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)

theorem val_cΩ_ne {c : ℂ} (hc : c ≠ 0) : vΩ (cΩ c) = 1 := val_C c hc

theorem val_sub_lt_trans {x y z : Ωm} (h1 : vΩ (x - y) < 1) (h2 : vΩ (y - z) < 1) : vΩ (x - z) < 1 := by
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)

theorem val_eq_one_of_cong {x y : Ωm} (hy : vΩ y = 1) (h : vΩ (x - y) < 1) : vΩ x = 1 := by
  have : x = y + (x - y) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h), hy]

theorem val_mul_lt {x y : Ωm} (hx : vΩ x ≤ 1) (hy : vΩ y < 1) : vΩ (x * y) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

/-- **a `Q`-th root of `1 + s` near `ζ^n`** -/
theorem exists_tau (Q : ℕ) [NeZero Q] (n : ℕ) :
    ∃ τ : Ωm, τ ^ Q = 1 + sΩ ∧ vΩ (τ - cΩ (zeta Q ^ n)) < 1 := by
  classical
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  obtain ⟨τ0, hτ0⟩ := IsAlgClosed.exists_pow_nat_eq (1 + (sΩ : Ωm)) hQ
  have hprim : IsPrimitiveRoot (cΩ (zeta Q)) Q :=
    zeta_isPrimitiveRoot.map_of_injective (algebraMap ℂ Ωm).injective
  have hfac := congrArg (Polynomial.eval τ0) (Polynomial.X_pow_sub_one_eq_prod hQ hprim)
  rw [Polynomial.eval_prod] at hfac
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C, hτ0, add_sub_cancel_left] at hfac
  -- some factor is small
  have hτv : vΩ τ0 ≤ 1 := by
    by_contra h; push Not at h
    have : 1 < vΩ τ0 ^ Q := one_lt_pow₀ h (NeZero.ne Q)
    rw [← map_pow, hτ0, one_add_unit] at this; exact lt_irrefl _ this
  obtain ⟨μ, hμ, hsmall⟩ : ∃ μ ∈ Polynomial.nthRootsFinset Q (1 : Ωm), vΩ (τ0 - μ) < 1 := by
    by_contra h; push Not at h
    have hμv : ∀ μ ∈ Polynomial.nthRootsFinset Q (1 : Ωm), vΩ μ ≤ 1 := by
      intro μ hμ
      have h1 : μ ^ Q = 1 := (Polynomial.mem_nthRootsFinset hQ 1).1 hμ
      by_contra h2; push Not at h2
      have : 1 < vΩ μ ^ Q := one_lt_pow₀ h2 (NeZero.ne Q)
      rw [← map_pow, h1, map_one] at this; exact lt_irrefl _ this
    have hall : ∀ μ ∈ Polynomial.nthRootsFinset Q (1 : Ωm), vΩ (τ0 - μ) = 1 := fun μ hμ =>
      le_antisymm (le_trans (Valuation.map_sub _ _ _) (max_le hτv (hμv μ hμ))) (h μ hμ)
    have := congrArg vΩ hfac
    rw [map_prod, Finset.prod_eq_one hall] at this
    exact absurd this (ne_of_lt val_s_lt)
  have hμ1 : μ ^ Q = 1 := (Polynomial.mem_nthRootsFinset hQ 1).1 hμ
  obtain ⟨j, hj, rfl⟩ := hprim.eq_pow_of_pow_eq_one hμ1
  refine ⟨cΩ (zeta Q) ^ (n + (Q - j)) * τ0, ?_, ?_⟩
  · rw [mul_pow, ← pow_mul, mul_comm (n + (Q - j)) Q, pow_mul, hprim.pow_eq_one, one_pow, one_mul, hτ0]
  · have e : cΩ (zeta Q) ^ (n + (Q - j)) * τ0 - cΩ (zeta Q ^ n) =
        cΩ (zeta Q) ^ (n + (Q - j)) * (τ0 - cΩ (zeta Q) ^ j) := by
      have : cΩ (zeta Q ^ n) = cΩ (zeta Q) ^ (n + (Q - j)) * cΩ (zeta Q) ^ j := by
        rw [← pow_add, show n + (Q - j) + j = n + Q by omega, pow_add, hprim.pow_eq_one, mul_one, map_pow]
      rw [this]; ring
    rw [e, map_mul, map_pow, val_cΩ_ne zeta_ne_zero', one_pow, one_mul]
    exact hsmall

/-- congruence modulo the maximal ideal of `V` -/
theorem cong_mul {a a' b b' : Ωm} (ha : vΩ a ≤ 1) (hb' : vΩ b' ≤ 1) (h1 : vΩ (a - a') < 1)
    (h2 : vΩ (b - b') < 1) : vΩ (a * b - a' * b') < 1 := by
  have : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (val_mul_lt ha h2)
    (by rw [mul_comm]; exact val_mul_lt hb' h1))

theorem cong_inv {a a' : Ωm} (ha : vΩ a = 1) (ha' : vΩ a' = 1) (h : vΩ (a - a') < 1) :
    vΩ (a⁻¹ - a'⁻¹) < 1 := by
  have h0 : a ≠ 0 := fun e => by rw [e, map_zero] at ha; exact zero_ne_one ha
  have h0' : a' ≠ 0 := fun e => by rw [e, map_zero] at ha'; exact zero_ne_one ha'
  have : a⁻¹ - a'⁻¹ = (a' - a) * (a⁻¹ * a'⁻¹) := by field_simp
  rw [this, map_mul, map_mul, map_inv₀, map_inv₀, ha, ha', inv_one, mul_one, mul_one, ← neg_sub,
    Valuation.map_neg]
  exact h

theorem geom_val {x y : Ωm} (hx : vΩ x ≤ 1) (hy : vΩ y ≤ 1) (m : ℕ) :
    vΩ (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) ≤ 1 :=
  Valuation.map_sum_le _ fun i _ => by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hx _) (pow_le_one' hy _)

theorem pow_cong {x y : Ωm} (hx : vΩ x ≤ 1) (hy : vΩ y ≤ 1) (h : vΩ (x - y) < 1) (m : ℕ) :
    vΩ (x ^ m - y ^ m) < 1 := by
  rw [← (Commute.all x y).geom_sum₂_mul m, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (geom_val hx hy m)) h

/-- **Taylor for monomials** (natural exponents) -/
theorem npow_taylor {x : Ωm} {c : ℂ} (hc : c ≠ 0) (hx : vΩ (x - cΩ c) < 1) (m : ℕ) :
    ∃ S : Ωm, vΩ S ≤ 1 ∧ vΩ (S - cΩ ((m : ℂ) * c ^ (m - 1))) < 1 ∧ x ^ m - cΩ c ^ m = (x - cΩ c) * S := by
  have hcv : vΩ (cΩ c) = 1 := val_cΩ_ne hc
  have hxv : vΩ x = 1 := val_eq_one_of_cong hcv hx
  refine ⟨∑ i ∈ range m, x ^ i * cΩ c ^ (m - 1 - i), geom_val hxv.le hcv.le m, ?_, ?_⟩
  · have e : cΩ ((m : ℂ) * c ^ (m - 1)) = ∑ i ∈ range m, cΩ c ^ i * cΩ c ^ (m - 1 - i) := by
      rw [Finset.sum_congr rfl fun i (hi : i ∈ range m) => by
        rw [← pow_add, show i + (m - 1 - i) = m - 1 by have := mem_range.1 hi; omega]]
      simp [map_mul]
    rw [e, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [← sub_mul, mul_comm]
    exact val_mul_lt (by rw [map_pow, hcv, one_pow]) (pow_cong hxv.le hcv.le hx i)
  · rw [mul_comm]; exact ((Commute.all x (cΩ c)).geom_sum₂_mul m).symm

theorem zpow_const_neg (c : ℂ) (hc : c ≠ 0) (k : ℕ) :
    ((-(k : ℤ) : ℤ) : ℂ) * c ^ (-(k : ℤ) - 1) = -((c ^ k)⁻¹ * (c ^ k)⁻¹ * ((k : ℂ) * c ^ (k - 1))) := by
  rcases k with _ | k
  · simp
  · rw [zpow_sub₀ hc, zpow_neg, zpow_natCast, zpow_one]
    rw [show (k + 1 - 1 : ℕ) = k by omega, pow_succ]
    push_cast
    field_simp

/-- **Taylor for Laurent monomials** at `x ≡ c`, `c ∈ ℂ^×` -/
theorem zpow_taylor {x : Ωm} {c : ℂ} (hc : c ≠ 0) (hx : vΩ (x - cΩ c) < 1) (u : ℤ) :
    ∃ S : Ωm, vΩ S ≤ 1 ∧ vΩ (S - cΩ ((u : ℂ) * c ^ (u - 1))) < 1 ∧ x ^ u - cΩ c ^ u = (x - cΩ c) * S := by
  have hcv : vΩ (cΩ c) = 1 := val_cΩ_ne hc
  have hxv : vΩ x = 1 := val_eq_one_of_cong hcv hx
  have hc0 : cΩ c ≠ 0 := (map_ne_zero _).2 hc
  have hx0 : x ≠ 0 := fun e => by rw [e, map_zero] at hxv; exact zero_ne_one hxv
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg u
  · obtain ⟨S, h1, h2, h3⟩ := npow_taylor hc hx k
    refine ⟨S, h1, ?_, by simpa using h3⟩
    rcases k with _ | k
    · simpa using h2
    · have : ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_natCast]; simpa using h2
  · obtain ⟨S, h1, h2, h3⟩ := npow_taylor hc hx k
    have hxk : vΩ (x ^ k) = 1 := by rw [map_pow, hxv, one_pow]
    have hck : vΩ (cΩ c ^ k) = 1 := by rw [map_pow, hcv, one_pow]
    have hcong : vΩ (x ^ k - cΩ c ^ k) < 1 := by rw [h3, mul_comm]; exact val_mul_lt h1 hx
    refine ⟨-((x ^ k)⁻¹ * (cΩ c ^ k)⁻¹ * S), ?_, ?_, ?_⟩
    · rw [Valuation.map_neg, map_mul, map_mul, map_inv₀, map_inv₀, hxk, hck]; simpa using h1
    · rw [zpow_const_neg c hc k, map_neg, map_mul, map_mul, map_inv₀, map_pow, sub_neg_eq_add, neg_add_eq_sub,
        ← neg_sub, Valuation.map_neg]
      have hA : vΩ ((x ^ k)⁻¹ * (cΩ c ^ k)⁻¹ - (cΩ c ^ k)⁻¹ * (cΩ c ^ k)⁻¹) < 1 := by
        rw [← sub_mul, map_mul, map_inv₀, hck, inv_one, mul_one]
        exact cong_inv hxk hck hcong
      refine cong_mul ?_ ?_ hA h2
      · rw [map_mul, map_inv₀, map_inv₀, hxk, hck]; simp
      · rcases eq_or_ne ((k : ℂ) * c ^ (k - 1)) 0 with h0 | h0
        · rw [h0, map_zero, map_zero]; simp
        · rw [val_cΩ_ne h0]
    · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp
      linear_combination (-1 : Ωm) * h3

/-! ## the field map `ε : ℂ(T,x) → Ω` -/

section eps

variable (Q : ℕ) [NeZero Q]

local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- `T ↦ τ`, `x ↦ ι(x)` on polynomials -/
def evΩ (τ : Ωm) : Rx →+* Ωm := eval₂Hom (algebraMap ℂ Ωm) fun o => o.elim τ fun a => φ (xsE a)

theorem evΩ_X_none (τ : Ωm) : evΩ τ (X none : Rx) = τ := by simp [evΩ]

theorem evΩ_X_some (τ : Ωm) (a : Idx m₁ m₂ m₃) : evΩ τ (X (some a) : Rx) = φ (xsE a) := by simp [evΩ]

theorem evΩ_C (τ : Ωm) (z : ℂ) : evΩ τ (C z : Rx) = cΩ z := by simp [evΩ]

theorem evΩ_substTQ {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (g : Rx) :
    evΩ τ (substTQ Q g) = φ (algebraMap _ (Kst m₁ m₂ m₃) (polarSubE g)) := by
  let F1 : Rx →+* Ωm := (evΩ τ).comp
    (aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o (MvPolynomial.X none ^ Q) (fun a => MvPolynomial.X (some a))) :
      Rx →ₐ[ℂ] Rx).toRingHom
  let F2 : Rx →+* Ωm := φ.comp ((algebraMap _ (Kst m₁ m₂ m₃)).comp (polarSubE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom)
  have : F1 = F2 := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [F1, F2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        MvPolynomial.algebraMap_eq, evΩ_C, AlgHom.commutes]
      show cΩ z = φ (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) (polarSubE (algebraMap ℂ Rx z)))
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply ℂ (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃),
        ← IsScalarTower.algebraMap_apply ℂ (Kst m₁ m₂ m₃) Ωm]
    · intro o
      rcases o with _ | a
      · simp only [F1, F2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Option.elim,
          map_pow, evΩ_X_none, hτ]
        rw [← φ_zsE]; rfl
      · simp only [F1, F2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Option.elim,
          evΩ_X_some]
        rfl
  exact congrArg (fun F : Rx →+* Ωm => F g) this

theorem evΩ_rotN (τ : Ωm) (j : ℕ) (f : Rx) : evΩ τ (rotN Q j f) = evΩ (cΩ (zeta Q ^ j) * τ) f := by
  have : (evΩ τ).comp (rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j) = evΩ (cΩ (zeta Q ^ j) * τ) := by
    apply MvPolynomial.ringHom_ext
    · intro z; rw [RingHom.comp_apply, rotN_C, evΩ_C, evΩ_C]
    · intro o
      rcases o with _ | a
      · rw [RingHom.comp_apply, rotN_X_none, map_mul, evΩ_C, evΩ_X_none, evΩ_X_none]
      · rw [RingHom.comp_apply, rotN_X_some, evΩ_X_some, evΩ_X_some]
  exact congrArg (fun F : Rx →+* Ωm => F f) this

theorem evΩ_injective {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) : Function.Injective (evΩ τ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  have hNf : (∏ j ∈ range Q, rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j f) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ h => hf0 (rotN_injective Q j (by rw [h, map_zero]))
  obtain ⟨g, hg⟩ := fixedPoly Q (rotN_prod_range Q f)
  have h0 : evΩ τ (∏ j ∈ range Q, rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j f) = 0 := by
    rw [map_prod]
    exact prod_eq_zero (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne Q))) (by rw [rotN_zero]; exact hf)
  rw [← hg, evΩ_substTQ Q hτ, map_eq_zero_iff _ (algebraMap (Kst m₁ m₂ m₃) Ωm).injective,
    map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h0
  have h0' : g = 0 := polarSubE_injective (by rw [h0, map_zero])
  rw [h0', substTQ_zero] at hg
  exact hNf hg.symm

theorem evΩ_alg_injective {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) : Function.Injective (evΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) τ) :=
  evΩ_injective Q hτ

/-- **`ε : ℂ(T,x) → Ω`** -/
def eps {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) : KT m₁ m₂ m₃ →+* Ωm := IsFractionRing.lift (evΩ_injective Q hτ)

theorem eps_alg {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (f : Rx) : eps Q hτ (algebraMap Rx _ f) = evΩ τ f :=
  IsFractionRing.lift_algebraMap _ _

theorem eps_varT {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) : eps Q hτ varT = τ := by
  rw [show (varT : KT m₁ m₂ m₃) = algebraMap Rx _ (X none) from rfl, eps_alg, evΩ_X_none]

theorem eps_varX {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (a : Idx m₁ m₂ m₃) : eps Q hτ (varX a) = φ (xsE a) := by
  rw [show (varX a : KT m₁ m₂ m₃) = algebraMap Rx _ (X (some a)) from rfl, eps_alg, evΩ_X_some]

theorem eps_C {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (z : ℂ) : eps Q hτ (algebraMap ℂ _ z) = cΩ z := by
  rw [← algebraMap_C, eps_alg, evΩ_C]

/-- **`ε ∘ psiQ = φ ∘ ι`** -/
theorem eps_psiQ {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (y : Kzx m₁ m₂ m₃) : eps Q hτ (IK.psiQ Q y) = φ (ι y) := by
  have : (eps Q hτ).comp (IK.psiQ Q) = φ.comp ι :=
    IsFractionRing.ringHom_ext (A := Rx) fun f => by
      simp only [RingHom.comp_apply, IK.psiQ_algebraMap, eps_alg, evΩ_substTQ Q hτ, ι_alg]
  exact congrArg (fun F : Kzx m₁ m₂ m₃ →+* Ωm => F y) this

end eps

end S3.PII
