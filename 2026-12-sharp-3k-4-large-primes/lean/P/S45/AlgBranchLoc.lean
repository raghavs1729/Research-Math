import P.S45.AlgBranchPhiInj

/-!
# S45/AlgBranchLoc — regularity at `T = u` in the parameter frame is a valuation subring

`PRegAt T Q u g` (`g · φ(D) = φ(N)`, `D(u) ≠ 0`) for `u ≠ 0` defines a valuation subring of `K_T` (`locRing`): closed under
the ring operations, and for `g ≠ 0` either `g` or `g⁻¹` is regular (factor `N = (T − u)^k N₁`, `D = (T − u)^l D₁`).
Valuation subrings are integrally closed in their field.
-/

open MvPolynomial Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)
open scoped LaurentPolynomial

noncomputable section

namespace S3.O15.AlgB

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

theorem evalU_lin (u : ℂˣ) : evalU (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u (lin u) = 0 := by
  simp [evalU, lin, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C, sub_eq_zero]

theorem evalU_toLaurent (u : ℂˣ) (f : Polynomial Rp) :
    evalU (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u (Polynomial.toLaurent f) = f.eval (algebraMap ℂ Rp u) := by
  rw [evalU, LaurentPolynomial.eval₂_toLaurent, Units.coe_map]
  rfl

/-- `N = (T − u)^k N₁` with `N₁(u) ≠ 0` -/
theorem exists_factor (u : ℂˣ) {N : LP} (hN : N ≠ 0) :
    ∃ (k : ℕ) (N₁ : LP), N = lin u ^ k * N₁ ∧ evalU u N₁ ≠ 0 := by
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow N
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    exact hN ((LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero.1 hf.symm)
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 (algebraMap ℂ Rp u)
  refine ⟨f.rootMultiplicity (algebraMap ℂ Rp u), Polynomial.toLaurent q * 𝐓 (-(n : ℤ)), ?_, ?_⟩
  · have h1 : Polynomial.toLaurent (Polynomial.X - Polynomial.C (algebraMap ℂ Rp u)) = lin u := by
      rw [map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, lin]
    have h2 : N = Polynomial.toLaurent f * 𝐓 (-(n : ℤ)) := by
      rw [hf, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    have hq' : Polynomial.toLaurent f = lin u ^ f.rootMultiplicity (algebraMap ℂ Rp u) * Polynomial.toLaurent q := by
      conv_lhs => rw [hq]
      rw [map_mul, map_pow, h1]
    rw [h2, hq', mul_assoc]
  · rw [map_mul, evalU_toLaurent]
    refine mul_ne_zero (fun h => hnd (Polynomial.dvd_iff_isRoot.2 h)) ?_
    simp only [evalU, LaurentPolynomial.eval₂_T]
    exact Units.ne_zero _

section T

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)

theorem phiQ_lin (w : ℂ) : phiQ T Q (lin w) = (varT : KT m₁ m₂ m₃) - algebraMap ℂ _ w := by
  rw [lin, map_sub, IK.phi_T, zpow_one, IK.phi_C, AlgHom.commutes]

theorem phiQ_lin_ne (w : ℂ) : phiQ T Q (lin w) ≠ 0 := by rw [phiQ_lin]; exact IK.varT_sub_ne_zero w

include hne

/-- every element of `K_T` is `φ(N)/φ(D)` -/
theorem exists_frac (g : KT m₁ m₂ m₃) : ∃ N Dd : LP, phiQ T Q Dd ≠ 0 ∧ g * phiQ T Q Dd = phiQ T Q N := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) g
  obtain ⟨N, hN⟩ := alg_mem_phi T Q hne a
  obtain ⟨Dd, hD⟩ := alg_mem_phi T Q hne b
  have hb' : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (KT m₁ m₂ m₃) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  exact ⟨N, Dd, by rw [hD]; exact hb', by rw [hN, hD, div_mul_cancel₀ _ hb']⟩

/-- **the local ring at `T = u` in the parameter frame** -/
def locRing (u : ℂˣ) : ValuationSubring (KT m₁ m₂ m₃) where
  carrier := {g | PRegAt T Q u g}
  zero_mem' := ⟨0, 1, by simp, by simp [evalU]⟩
  one_mem' := ⟨1, 1, by simp, by simp [evalU]⟩
  add_mem' := by
    rintro g g' ⟨N, Dd, h, hD⟩ ⟨N', Dd', h', hD'⟩
    refine ⟨N * Dd' + N' * Dd, Dd * Dd', ?_, by rw [map_mul]; exact mul_ne_zero hD hD'⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring
  mul_mem' := by
    rintro g g' ⟨N, Dd, h, hD⟩ ⟨N', Dd', h', hD'⟩
    refine ⟨N * N', Dd * Dd', ?_, by rw [map_mul]; exact mul_ne_zero hD hD'⟩
    rw [map_mul, map_mul, ← h, ← h']; ring
  neg_mem' := by
    rintro g ⟨N, Dd, h, hD⟩
    exact ⟨-N, Dd, by rw [map_neg, ← h]; ring, hD⟩
  mem_or_inv_mem' := by
    intro g
    by_cases hg : g = 0
    · left; rw [hg]; exact ⟨0, 1, by simp, by simp [evalU]⟩
    obtain ⟨N, Dd, hD0, h⟩ := exists_frac T Q hne g
    have hN0 : N ≠ 0 := by rintro rfl; rw [map_zero] at h; exact hg ((mul_eq_zero.1 h).resolve_right hD0)
    have hDd0 : Dd ≠ 0 := by rintro rfl; exact hD0 (map_zero _)
    obtain ⟨k, N₁, rfl, hN₁⟩ := exists_factor u hN0
    obtain ⟨l, D₁, rfl, hD₁⟩ := exists_factor u hDd0
    have hl := phiQ_lin_ne T Q (u : ℂ)
    rw [map_mul, map_mul, map_pow, map_pow] at h
    rw [map_mul, map_pow] at hD0
    have hD₁0 : phiQ T Q D₁ ≠ 0 := right_ne_zero_of_mul hD0
    rcases le_total l k with hlk | hkl
    · left
      refine ⟨lin u ^ (k - l) * N₁, D₁, ?_, hD₁⟩
      rw [map_mul, map_pow]
      apply mul_left_cancel₀ (pow_ne_zero l hl)
      rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlk, ← h]; ring
    · right
      have hN₁0 : phiQ T Q N₁ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h
        exact hg ((mul_eq_zero.1 h).resolve_right hD0)
      refine ⟨lin u ^ (l - k) * D₁, N₁, ?_, hN₁⟩
      rw [map_mul, map_pow]
      have e : phiQ T Q (lin u) ^ l = phiQ T Q (lin u) ^ (l - k) * phiQ T Q (lin u) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkl]
      rw [e] at h hD0
      have hk : phiQ T Q (lin u) ^ k ≠ 0 := pow_ne_zero _ hl
      have h' : phiQ T Q N₁ = g * (phiQ T Q (lin u) ^ (l - k) * phiQ T Q D₁) :=
        mul_left_cancel₀ hk (by rw [← h]; ring)
      rw [h', inv_mul_cancel_left₀ hg]

theorem mem_locRing {u : ℂˣ} {g : KT m₁ m₂ m₃} : g ∈ locRing T Q hne u ↔ PRegAt T Q u g := Iff.rfl

example (u : ℂˣ) : IsIntegrallyClosed (locRing T Q hne u) := inferInstance

end T

end S3.O15.AlgB
