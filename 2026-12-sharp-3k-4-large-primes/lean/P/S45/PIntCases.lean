import P.S45.PIntFrame
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# S45/PIntCases — block I: the case split (port of `QInt.integral_offS`, `QC/QIntCases.lean`)

`integralOffS0_of`: `GridData`, `PDerExists`, `EigenRoot`, `KerA`, `JacA` ⟹ `IntegralOffS0`.

Cases for the valuation `w` (trivial on `ℂ(p)`):
* `w(T) < 1`: frame at `0`, `φ_a = T^{-B_a}`;
* `w(T) > 1`: frame at `∞`, `φ_a = T^{-E_a}`;
* `w(T) = 1` and `w(T − ζ^n) = 1` for all `n < ⌊aQ⌋`: `φ = 1`, `d` = the unit part of the determinants;
* `w(T) = 1` and `w(T − ζ^{n₀}) < 1` for some `n₀ < ⌊aQ⌋`: then `n₀` is in the band (the hypothesis excludes
  `n₀ ≤ ⌊aQ⌋ − L`), the section vanishes at `ζ^{n₀}`, and `φ = (T − ζ^{n₀})⁻¹` (`w2-a6.tex` l.868–872).
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option linter.ambiguousOpen false
set_option linter.deprecated false
set_option linter.style.haveILetI false

namespace Circle

namespace S45

namespace PInt

open Sep LaurentPolynomial

variable {m₁ m₂ m₃ : ℕ}


theorem laurent_sum {K : Type*} [Field K] (f : K[T;T⁻¹]) :
    f = ∑ k ∈ f.coeff.support, (LaurentPolynomial.C (f.coeff k) * LaurentPolynomial.T k : K[T;T⁻¹]) := by
  classical
  ext n
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  have h : ∀ i, (LaurentPolynomial.C (f.coeff i) * LaurentPolynomial.T i : K[T;T⁻¹]).coeff n =
      if i = n then f.coeff i else 0 := by
    intro i
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_apply]
  simp only [h]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · exact Finsupp.notMem_support_iff.1 hn

theorem TF_zpow (k : ℤ) : (TF : (FTA m₁ m₂ m₃)) ^ k = (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.T k) := by
  have hn : ∀ n : ℕ, (TF : (FTA m₁ m₂ m₃)) ^ n = (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.T n) := by
    intro n; rw [TF, ← map_pow, LaurentPolynomial.T_pow, mul_one]
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, hn]
  | negSucc n =>
    rw [zpow_negSucc, hn]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, ← LaurentPolynomial.T_add,
      show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by rw [Int.negSucc_eq]; push_cast; ring,
      LaurentPolynomial.T_zero, map_one]

theorem TF_ne_zero : (TF : (FTA m₁ m₂ m₃)) ≠ 0 := by
  intro h
  have := TF_zpow (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 0
  have e : (TF : (FTA m₁ m₂ m₃)) * (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.T (-1)) = 1 := by
    rw [TF, ← map_mul, ← LaurentPolynomial.T_add, show (1 : ℤ) + -1 = 0 by norm_num,
      LaurentPolynomial.T_zero, map_one]
  rw [h, zero_mul] at e
  exact zero_ne_one e

theorem cF_eq (x : Fp m₁ m₂ m₃) : (cF x : (FTA m₁ m₂ m₃)) = (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.C x) := rfl

theorem alg_linF (Q : ℕ) [NeZero Q] (n : ℕ) : (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (linF m₁ m₂ m₃ Q n) = (TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n) := by
  rw [linF, map_sub]; rfl

theorem alg_injective : Function.Injective (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) := IsFractionRing.injective _ _

theorem linA_ne_zero (z : ℂ) : (TF : (FTA m₁ m₂ m₃)) - cC z ≠ 0 := by
  intro h
  have h0 : (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) z)) = 0 := by
    rw [map_sub]; exact h
  have h1 : (LaurentPolynomial.T 1 : (LaurentPolynomial (Fp m₁ m₂ m₃))) = LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) z) :=
    sub_eq_zero.1 (alg_injective (h0.trans (map_zero _).symm))
  have e1 : (LaurentPolynomial.T 1 : (LaurentPolynomial (Fp m₁ m₂ m₃))).coeff 1 = 1 := by
    rw [show (LaurentPolynomial.T 1 : (LaurentPolynomial (Fp m₁ m₂ m₃))) = LaurentPolynomial.C 1 * LaurentPolynomial.T 1 by
      rw [map_one, one_mul], ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_apply]
    simp
  have e2 : (LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) z) : (LaurentPolynomial (Fp m₁ m₂ m₃))).coeff 1 = 0 := by
    rw [show (LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) z) : (LaurentPolynomial (Fp m₁ m₂ m₃))) =
      LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) z) * LaurentPolynomial.T 0 by
        rw [LaurentPolynomial.T_zero, mul_one], ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_apply]
    simp
  rw [h1, e2] at e1
  exact zero_ne_one e1

section Val

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation (FTA m₁ m₂ m₃) Γ)

theorem alg_sum (f : (LaurentPolynomial (Fp m₁ m₂ m₃))) : (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) f = ∑ k ∈ f.coeff.support, cF (f.coeff k) * (TF : (FTA m₁ m₂ m₃)) ^ k := by
  have e := congrArg (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (laurent_sum f)
  rw [map_sum] at e
  rw [e]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, TF_zpow]; rfl

theorem val_alg_le (hv : ∀ k : Fp m₁ m₂ m₃, v (cF k) ≤ 1) (f : (LaurentPolynomial (Fp m₁ m₂ m₃)))
    (h : ∀ k ∈ f.coeff.support, v ((TF : (FTA m₁ m₂ m₃)) ^ k) ≤ 1) : v ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) f) ≤ 1 := by
  rw [alg_sum]
  refine Valuation.map_sum_le v fun k hk => ?_
  rw [map_mul]
  exact mul_le_one' (hv _) (h k hk)

theorem val_cF (hv : ∀ k : Fp m₁ m₂ m₃, v (cF k) ≤ 1) {c : Fp m₁ m₂ m₃} (hc : c ≠ 0) : v (cF c) = 1 := by
  refine le_antisymm (hv c) ?_
  have e : (cF c : (FTA m₁ m₂ m₃)) * cF c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have e2 := congrArg v e
  rw [map_mul, map_one] at e2
  calc (1 : Γ) = v (cF c) * v (cF c⁻¹) := e2.symm
    _ ≤ v (cF c) * 1 := mul_le_mul' le_rfl (hv _)
    _ = v (cF c) := mul_one _

theorem val_alg_unit (hv : ∀ k : Fp m₁ m₂ m₃, v (cF k) ≤ 1) (f : (LaurentPolynomial (Fp m₁ m₂ m₃)))
    (h0 : (0 : ℤ) ∈ f.coeff.support) (h : ∀ k ∈ f.coeff.support, k ≠ 0 → v ((TF : (FTA m₁ m₂ m₃)) ^ k) < 1) :
    v ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) f) = 1 := by
  classical
  rw [alg_sum, ← Finset.add_sum_erase _ _ h0, zpow_zero, mul_one]
  have h1 : v (cF (f.coeff 0)) = 1 := val_cF v hv (Finsupp.mem_support_iff.1 h0)
  have h2 : v (∑ k ∈ f.coeff.support.erase 0, cF (f.coeff k) * (TF : (FTA m₁ m₂ m₃)) ^ k) < 1 := by
    refine Valuation.map_sum_lt v one_ne_zero fun k hk => ?_
    rw [map_mul]
    have hk' := Finset.mem_erase.1 hk
    calc v (cF (f.coeff k)) * v ((TF : (FTA m₁ m₂ m₃)) ^ k) ≤ 1 * v ((TF : (FTA m₁ m₂ m₃)) ^ k) := mul_le_mul' (hv _) le_rfl
      _ = v ((TF : (FTA m₁ m₂ m₃)) ^ k) := one_mul _
      _ < 1 := h k hk'.2 hk'.1
  rw [Valuation.map_add_eq_of_lt_left v (by rw [h1]; exact h2), h1]

end Val

section Zpow

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem zp_le {x : Γ} (hx : x ≤ 1) {k : ℤ} (hk : 0 ≤ k) : x ^ k ≤ 1 := by
  lift k to ℕ using hk
  rw [zpow_natCast]; exact pow_le_one' hx k

theorem zp_lt {x : Γ} (hx : x < 1) {k : ℤ} (hk : 0 < k) : x ^ k < 1 := by
  lift k to ℕ using hk.le
  rw [zpow_natCast]; exact pow_lt_one' hx (by omega)

theorem zp_le' {x : Γ} (hx : 1 ≤ x) {k : ℤ} (hk : k ≤ 0) : x ^ k ≤ 1 := by
  have h0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have : x ^ k = x⁻¹ ^ (-k) := by rw [inv_zpow', neg_neg]
  rw [this]
  exact zp_le ((inv_le_one₀ h0).2 hx) (by omega)

theorem zp_lt' {x : Γ} (hx : 1 < x) {k : ℤ} (hk : k < 0) : x ^ k < 1 := by
  have h0 : 0 < x := lt_trans zero_lt_one hx
  have : x ^ k = x⁻¹ ^ (-k) := by rw [inv_zpow', neg_neg]
  rw [this]
  exact zp_lt ((inv_lt_one₀ h0).2 hx) (by omega)

/-- `v(x^u − y^u) ≤ v(x − y)` for units `x`, `y` and `u : ℤ` -/
theorem val_zpow_sub {K : Type*} [Field K] (v : Valuation K Γ) {x y : K} (hx : v x = 1) (hy : v y = 1)
    (u : ℤ) : v (x ^ u - y ^ u) ≤ v (x - y) := by
  have hnat : ∀ n : ℕ, v (x ^ n - y ^ n) ≤ v (x - y) := by
    intro n
    rw [← geom_sum₂_mul, map_mul]
    have : v (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ 1 := by
      refine Valuation.map_sum_le v fun i _ => ?_
      rw [map_mul, map_pow, map_pow, hx, hy, one_pow, one_pow, one_mul]
    calc v (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) * v (x - y) ≤ 1 * v (x - y) :=
          mul_le_mul' this le_rfl
      _ = v (x - y) := one_mul _
  have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx; exact zero_ne_one hx
  have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
  cases u with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]; exact hnat n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    have e : (x ^ (n + 1))⁻¹ - (y ^ (n + 1))⁻¹ = -(x ^ (n + 1) - y ^ (n + 1)) * ((x ^ (n + 1))⁻¹ * (y ^ (n + 1))⁻¹) := by
      field_simp
      ring
    rw [e, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, map_pow, map_pow, hx, hy, one_pow,
      inv_one, one_mul, mul_one]
    exact hnat (n + 1)

end Zpow

section Der

variable {δ : Idx m₁ m₂ m₃ → (FTA m₁ m₂ m₃) → (FTA m₁ m₂ m₃)} (hδ : IsPDer δ)
include hδ

theorem IsPDer.TFz (c : Idx m₁ m₂ m₃) (k : ℤ) : δ c ((TF : (FTA m₁ m₂ m₃)) ^ k) = 0 := by
  rw [TF_zpow]; exact hδ.T c k

theorem IsPDer.one (c : Idx m₁ m₂ m₃) : δ c 1 = 0 := by
  have := hδ.const c 1
  rwa [map_one] at this

theorem IsPDer.inv (c : Idx m₁ m₂ m₃) {x : (FTA m₁ m₂ m₃)} (hx : x ≠ 0) (h0 : δ c x = 0) : δ c x⁻¹ = 0 := by
  have h1 := hδ.mul c x x⁻¹
  rw [mul_inv_cancel₀ hx, hδ.one, h0, mul_zero, add_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left hx

theorem IsPDer.lin (c : Idx m₁ m₂ m₃) (z : ℂ) : δ c ((TF : (FTA m₁ m₂ m₃)) - cC z) = 0 := by
  have h1 := hδ.add c ((TF : (FTA m₁ m₂ m₃)) - cC z) (cC z)
  rw [sub_add_cancel, hδ.const, add_zero] at h1
  rw [← h1]
  exact hδ.T c 1

end Der

/-- transport of a Laurent frame identity to `F` -/
theorem frame_map (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)
    (X : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃))) (dL : (LaurentPolynomial (Fp m₁ m₂ m₃)))
    (hX : GLm T Q cl * X = dL • (1 : Matrix _ _ (LaurentPolynomial (Fp m₁ m₂ m₃)))) :
    GA T Q cl * X.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) = (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dL • (1 : Matrix _ _ (FTA m₁ m₂ m₃)) := by
  classical
  have hGA : GA T Q cl = (GLm T Q cl).map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) := by ext a b; rfl
  have := congrArg (fun M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)) => M.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) hX
  simp only [Matrix.map_mul] at this
  rw [hGA, this]
  ext a b
  by_cases h : a = b <;> simp [Matrix.smul_apply, Matrix.one_apply, h]

/-- the section field after substitution is integral where `T` is a unit -/
theorem sum_dig_le {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation (FTA m₁ m₂ m₃) Γ)
    (hv : ∀ k : Fp m₁ m₂ m₃, v (cF k) ≤ 1) (S : Finset ℤ) (g : ℤ → Fp m₁ m₂ m₃) (t : ℤ → (FTA m₁ m₂ m₃))
    (ht : ∀ u ∈ S, v (t u) ≤ 1) : v (∑ u ∈ S, cF (g u) * t u) ≤ 1 := by
  refine Valuation.map_sum_le v fun u hu => ?_
  rw [map_mul]
  exact mul_le_one' (hv _) (ht u hu)

/-- **block I**: integrality off `𝒮 ∪ {T = 1}` from the pieces -/
theorem integralOffS0_of (hG : GridData) (hD : PDerExists) (hE : EigenRoot) (hK : KerA) (hJ : JacA) :
    IntegralOffS0 := by
  classical
  intro m₁ m₂ m₃ MM S3 ED L dF
  obtain ⟨q₀, Q₀, hq₀, H⟩ := hG MM
  refine ⟨q₀, Q₀, hq₀, fun Q _ hQ hadm k c Y hc hband hY hsec Ω _ ι ψb hψ Γ _ w hw hcase s hs => ?_⟩
  obtain ⟨Bz, Ez, hdig, ⟨A0, d0, h0G, h0A, h0d, h0c⟩, ⟨Ai, di, hiG, hiA, hid, hic⟩, hn⟩ := H Q hQ hadm
  let wF : Valuation ((FTA m₁ m₂ m₃)) Γ := w.comap ι
  have hwF : ∀ x : Fp m₁ m₂ m₃, wF (cF x) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero]; exact zero_le_one
    · exact (hw x hx).le
  have hwv : ∀ f : (FTA m₁ m₂ m₃), w (ι f) = wF f := fun f => rfl
  have hT0 : (TF : (FTA m₁ m₂ m₃)) ≠ 0 := TF_ne_zero
  have hsecT : ∀ a, substA MM.T Q clA (Y a) =
      ∑ u ∈ MM.T.digitsOfArc Q clA a, cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * (TF : (FTA m₁ m₂ m₃)) ^ u :=
    fun a => hsec a
  have hδT : ∀ (n : Idx m₁ m₂ m₃ → ℤ) (δ : Idx m₁ m₂ m₃ → (FTA m₁ m₂ m₃) → (FTA m₁ m₂ m₃)), IsPDer δ →
      ∀ c' a, δ c' ((TF : (FTA m₁ m₂ m₃)) ^ (-n a)) = 0 := fun n δ hδ c' a => hδ.TFz c' _
  -- `φ_a h_a` for `φ_a = T^{-n_a}`
  have hshift : ∀ (n : Idx m₁ m₂ m₃ → ℤ) a, (TF : (FTA m₁ m₂ m₃)) ^ (-n a) * substA MM.T Q clA (Y a) =
      ∑ u ∈ MM.T.digitsOfArc Q clA a,
        cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * (TF : (FTA m₁ m₂ m₃)) ^ (u - n a) := by
    intro n a
    rw [hsecT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sub_eq_add_neg, zpow_add₀ hT0]; ring
  rcases lt_trichotomy (w (ι TF)) 1 with hlt | heq | hgt
  · -- the point `0`
    have hlt' : wF TF < 1 := hlt
    refine integral_frame hD hE hK hJ MM.T ED Q clA Y hY Ω ι ψb hψ Γ w hw
      (fun a => (TF : (FTA m₁ m₂ m₃)) ^ (-Bz a)) (fun a => zpow_ne_zero _ hT0) (hδT Bz)
      (A0.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) d0) ?_ ?_ ?_ ?_ s hs
    · have := frame_map MM.T Q clA _ d0 h0G
      rw [← this]
      congr 1
      ext a b
      simp only [Matrix.map_apply, Matrix.of_apply, map_mul, TF_zpow]
    · intro a b
      rw [hwv, Matrix.map_apply]
      exact val_alg_le wF hwF _ fun k hk => by
        rw [map_zpow₀]; exact zp_le hlt'.le (h0A a b k hk)
    · rw [hwv]
      refine val_alg_unit wF hwF d0 (Finsupp.mem_support_iff.2 h0c) fun k hk hk0 => ?_
      rw [map_zpow₀]
      exact zp_lt hlt' (lt_of_le_of_ne (h0d k hk) (Ne.symm hk0))
    · intro a
      rw [hwv, hshift Bz a]
      refine sum_dig_le wF hwF _ _ _ fun u hu => ?_
      rw [hdig a, Finset.mem_Icc] at hu
      rw [map_zpow₀]
      exact zp_le hlt'.le (by omega)
  · -- `w(T) = 1`
    have heq' : wF TF = 1 := heq
    have hTk : ∀ k : ℤ, wF ((TF : (FTA m₁ m₂ m₃)) ^ k) = 1 := fun k => by rw [map_zpow₀, heq', one_zpow]
    have hall : ∀ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) = 1 :=
      hcase.resolve_left (fun h => h heq)
    set N := ⌊MM.T.A.mass * Q⌋₊ with hN
    have hNQ : N ≤ Q := by
      refine Nat.floor_le_of_le ?_
      have h3 := MM.le_third
      have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
      nlinarith
    have hprim : IsPrimitiveRoot (zeta Q) Q := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
    have hcC : ∀ z : ℂ, z ≠ 0 → wF (cC z) = 1 := fun z hz =>
      val_cF wF hwF ((map_ne_zero (algebraMap ℂ (Fp m₁ m₂ m₃))).2 hz)
    have hζ0 : zeta Q ≠ 0 := hprim.ne_zero (NeZero.ne Q)
    have hlinle : ∀ n : ℕ, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) ≤ 1 := fun n => by
      refine le_trans (Valuation.map_sub wF _ _) (max_le heq'.le ?_)
      exact (hcC _ (pow_ne_zero _ hζ0)).le
    have hsub1 : ∀ a, wF (substA MM.T Q clA (Y a)) ≤ 1 := fun a => by
      rw [hsecT]
      exact sum_dig_le wF hwF _ _ _ fun u _ => (hTk u).le
    -- the unit part of the determinants
    have hdd : ∀ (n₀ : ℕ) (c' : Fp m₁ m₂ m₃) (k' : ℤ) (e : ℕ → ℕ), c' ≠ 0 →
        (∀ n ∈ (Finset.range N).erase n₀, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1) →
        wF ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.C c' * LaurentPolynomial.T k' *
          ∏ n ∈ (Finset.range N).erase n₀, linF m₁ m₂ m₃ Q n ^ e n)) = 1 := by
      intro n₀ c' k' e hc' hunit
      rw [map_mul, map_mul, map_mul, map_mul, ← cF_eq, val_cF wF hwF hc', ← TF_zpow, hTk, one_mul, one_mul,
        map_prod, map_prod]
      refine Finset.prod_eq_one fun n hn' => ?_
      rw [map_pow, map_pow, alg_linF, hunit n hn', one_pow]
    by_cases hex : ∃ n₀, n₀ < N ∧ wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n₀)) ≠ 1
    · -- a band point
      obtain ⟨n₀, hn₀, hne⟩ := hex
      have hlt0 : wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n₀)) < 1 := lt_of_le_of_ne (hlinle n₀) hne
      set lin : (FTA m₁ m₂ m₃) := TF - cC (zeta Q ^ n₀) with hlin
      have hlin0 : lin ≠ 0 := linA_ne_zero _
      have hband0 : N - L < n₀ := by
        by_contra hcon
        exact hne (hall n₀ (Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩))
      have hunit : ∀ n ∈ (Finset.range N).erase n₀, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1 := by
        intro n hn'
        obtain ⟨hnn, hnN⟩ := Finset.mem_erase.1 hn'
        rw [Finset.mem_range] at hnN
        have hzz : zeta Q ^ n₀ - zeta Q ^ n ≠ 0 := by
          intro h0
          exact hnn (hprim.pow_inj (by omega) (by omega) (sub_eq_zero.1 h0).symm)
        have e : (TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n) = cC (zeta Q ^ n₀ - zeta Q ^ n) + lin := by
          rw [hlin, map_sub]; ring
        rw [e, Valuation.map_add_eq_of_lt_left wF (by rw [hcC _ hzz]; exact hlt0), hcC _ hzz]
      obtain ⟨A, π, c', k', e, hGA, hc', hπ⟩ := hn n₀
      set dd : (LaurentPolynomial (Fp m₁ m₂ m₃)) := LaurentPolynomial.C c' * LaurentPolynomial.T k' *
        ∏ n ∈ (Finset.range N).erase n₀, linF m₁ m₂ m₃ Q n ^ e n with hddef
      have hπ0 : (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π ≠ 0 := by
        rcases hπ with h1 | ⟨_, h1⟩
        · rw [h1, map_one]; exact one_ne_zero
        · rw [h1, alg_linF]; exact hlin0
      have hπle : wF (lin * ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π)⁻¹) ≤ 1 := by
        rcases hπ with h1 | ⟨_, h1⟩
        · rw [h1, map_one, inv_one, mul_one]; exact hlt0.le
        · rw [h1, alg_linF, ← hlin, mul_inv_cancel₀ hlin0, map_one]
      have hbv : ∀ a, ∑ u ∈ MM.T.digitsOfArc Q clA a,
          cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * (cC (zeta Q ^ n₀) : (FTA m₁ m₂ m₃)) ^ u = 0 := by
        intro a
        have h0 := hband n₀ (Finset.mem_Ioc.2 ⟨hband0, hn₀.le⟩) a
        have h1 := congrArg (fun f => (cF (algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃) f) :
          (FTA m₁ m₂ m₃))) h0
        simp only [map_sum, map_mul, map_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        rw [zpow_natCast, ← map_zpow₀]
        show _ = cF (algebraMap ℂ (Fp m₁ m₂ m₃) _)
        rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃)]
        rfl
      refine integral_frame hD hE hK hJ MM.T ED Q clA Y hY Ω ι ψb hψ Γ w hw
        (fun _ => lin⁻¹) (fun _ => inv_ne_zero hlin0)
        (fun δ hδ c' _ => hδ.inv c' hlin0 (hδ.lin c' _))
        ((lin * ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π)⁻¹) • A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dd) ?_ ?_ ?_ ?_ s hs
      · have h1 := frame_map MM.T Q clA A _ hGA
        rw [map_mul] at h1
        have e2 : (Matrix.of fun a b => lin⁻¹ * ((lin * ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π)⁻¹) • A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) a b) =
            ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π)⁻¹ • A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          field_simp
        rw [e2, Matrix.mul_smul, h1, smul_smul, inv_mul_cancel_left₀ hπ0]
      · intro a b
        rw [hwv, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.map_apply]
        exact mul_le_one' hπle (val_alg_le wF hwF _ fun k' _ => (hTk k').le)
      · rw [hwv]; exact hdd n₀ c' k' e hc' hunit
      · intro a
        rw [hwv]
        have e3 : substA MM.T Q clA (Y a) = ∑ u ∈ MM.T.digitsOfArc Q clA a,
            cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) *
              ((TF : (FTA m₁ m₂ m₃)) ^ u - (cC (zeta Q ^ n₀) : (FTA m₁ m₂ m₃)) ^ u) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [hbv a, sub_zero, hsecT]
        rw [e3, Finset.mul_sum]
        refine Valuation.map_sum_le wF fun u _ => ?_
        rw [show lin⁻¹ * (cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) *
            ((TF : (FTA m₁ m₂ m₃)) ^ u - (cC (zeta Q ^ n₀) : (FTA m₁ m₂ m₃)) ^ u)) =
          cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) *
            (lin⁻¹ * ((TF : (FTA m₁ m₂ m₃)) ^ u - (cC (zeta Q ^ n₀) : (FTA m₁ m₂ m₃)) ^ u)) by ring, map_mul]
        refine mul_le_one' (hwF _) ?_
        rw [map_mul, map_inv₀]
        have hlv : wF lin ≠ 0 := (Valuation.ne_zero_iff wF).2 hlin0
        rw [inv_mul_le_iff₀ (zero_lt_iff.2 hlv), mul_one]
        exact val_zpow_sub wF heq' (hcC _ (pow_ne_zero _ hζ0)) u
    · -- all determinants are units
      have hunit : ∀ n ∈ (Finset.range N).erase N, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1 := by
        intro n hn'
        by_contra hcon
        exact hex ⟨n, Finset.mem_range.1 (Finset.mem_erase.1 hn').2, hcon⟩
      obtain ⟨A, π, c', k', e, hGA, hc', hπ⟩ := hn N
      have hπ1 : π = 1 := hπ.resolve_right (fun h => lt_irrefl _ h.1)
      rw [hπ1, one_mul] at hGA
      refine integral_frame hD hE hK hJ MM.T ED Q clA Y hY Ω ι ψb hψ Γ w hw
        (fun _ => 1) (fun _ => one_ne_zero) (fun δ hδ c' _ => hδ.one c')
        (A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.C c' * LaurentPolynomial.T k' *
          ∏ n ∈ (Finset.range N).erase N, linF m₁ m₂ m₃ Q n ^ e n)) ?_ ?_ ?_ ?_ s hs
      · have h1 := frame_map MM.T Q clA A _ hGA
        rw [← h1]
        congr 1
        ext a b
        simp only [Matrix.of_apply, one_mul]
      · intro a b
        rw [hwv, Matrix.map_apply]
        exact val_alg_le wF hwF _ fun k' _ => (hTk k').le
      · rw [hwv]; exact hdd N c' k' e hc' hunit
      · intro a
        rw [hwv, one_mul]
        exact hsub1 a
  · -- the point `∞`
    have hgt' : 1 < wF TF := hgt
    refine integral_frame hD hE hK hJ MM.T ED Q clA Y hY Ω ι ψb hψ Γ w hw
      (fun a => (TF : (FTA m₁ m₂ m₃)) ^ (-Ez a)) (fun a => zpow_ne_zero _ hT0) (hδT Ez)
      (Ai.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) di) ?_ ?_ ?_ ?_ s hs
    · have := frame_map MM.T Q clA _ di hiG
      rw [← this]
      congr 1
      ext a b
      simp only [Matrix.map_apply, Matrix.of_apply, map_mul, TF_zpow]
    · intro a b
      rw [hwv, Matrix.map_apply]
      exact val_alg_le wF hwF _ fun k hk => by
        rw [map_zpow₀]; exact zp_le' hgt'.le (hiA a b k hk)
    · rw [hwv]
      refine val_alg_unit wF hwF di (Finsupp.mem_support_iff.2 hic) fun k hk hk0 => ?_
      rw [map_zpow₀]
      exact zp_lt' hgt' (lt_of_le_of_ne (hid k hk) hk0)
    · intro a
      rw [hwv, hshift Ez a]
      refine sum_dig_le wF hwF _ _ _ fun u hu => ?_
      rw [hdig a, Finset.mem_Icc] at hu
      rw [map_zpow₀]
      exact zp_le' hgt'.le (by omega)

end PInt

end S45

end Circle
