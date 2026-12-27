import Mathlib

/-!
# Fourier components of an integral element of `K[T]/(T^Q - z)`

`K ⊇ ℂ` a field, `O` a valuation subring of `K` containing `ℂ`, `z ∈ K`, `Q > 0`. If
`f = Σ_{k<Q} a_k T^k ∈ K[T]/(T^Q - z)` is integral over `O`, then `z^k a_k^Q ∈ O` for every `k < Q`
(each `Q a_k T^k = Σ_j ζ^{-jk} f(ζ^j T)` is integral, and its `Q`-th power lies in `K`).
-/

open Polynomial

namespace CirclePlan.Curve

variable {K : Type*} [Field K] [Algebra ℂ K]

omit [Algebra ℂ K] in
/-- Root-of-unity twist of `K[T]/(T^Q - z)`: `T ↦ c T` for `c^Q = 1`. -/
theorem fourierA_twist_isIntegral (O : ValuationSubring K) (z : K) (Q : ℕ) (a : ℕ → K)
    (h : IsIntegral O (∑ k ∈ Finset.range Q,
      AdjoinRoot.of (X ^ Q - C z : K[X]) (a k) * AdjoinRoot.root (X ^ Q - C z : K[X]) ^ k))
    (c : K) (hc : c ^ Q = 1) :
    IsIntegral O (∑ l ∈ Finset.range Q,
      AdjoinRoot.of (X ^ Q - C z : K[X]) (a l * c ^ l) *
        AdjoinRoot.root (X ^ Q - C z : K[X]) ^ l) := by
  set g : K[X] := X ^ Q - C z with hg
  have hroot : AdjoinRoot.root g ^ Q = AdjoinRoot.of g z := by
    have := AdjoinRoot.eval₂_root g
    simp only [hg, eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.mp this
  have hev : g.eval₂ (Algebra.ofId K (AdjoinRoot g)) (AdjoinRoot.of g c * AdjoinRoot.root g) = 0 := by
    simp only [hg, eval₂_sub, eval₂_X_pow, eval₂_C]
    rw [mul_pow, ← map_pow, hc, map_one, one_mul, hroot]
    exact sub_self _
  let φ : AdjoinRoot g →ₐ[K] AdjoinRoot g :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId K (AdjoinRoot g)) _ hev
  have h2 := h.map (φ.restrictScalars O)
  convert h2 using 1
  simp only [AlgHom.restrictScalars_apply, map_sum, map_mul, map_pow, φ,
    AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_root, mul_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (Algebra.ofId K (AdjoinRoot g)) (a l) = AdjoinRoot.of g (a l) := rfl
  rw [this]; ring

omit [Algebra ℂ K] in
theorem fourierA_isIntegral_of (O : ValuationSubring K) (g : K[X]) (c : K) (hc : c ∈ O) :
    IsIntegral O (AdjoinRoot.of g c) :=
  isIntegral_algebraMap (R := O) (A := AdjoinRoot g) (x := ⟨c, hc⟩)

omit [Algebra ℂ K] in
theorem fourierA_geom (ζ : K) {Q : ℕ} (hζ : IsPrimitiveRoot ζ Q) {l k : ℕ} (hl : l < Q)
    (hk : k < Q) :
    ∑ j ∈ Finset.range Q, ζ ^ (j * (Q - k)) * (ζ ^ j) ^ l = if l = k then (Q : K) else 0 := by
  have e : ∀ j, ζ ^ (j * (Q - k)) * (ζ ^ j) ^ l = (ζ ^ (l + (Q - k))) ^ j := by
    intro j; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  simp_rw [e]
  split_ifs with hlk
  · subst hlk
    have : l + (Q - l) = Q := by omega
    rw [this, hζ.pow_eq_one]; simp
  · have hne : ζ ^ (l + (Q - k)) ≠ 1 := by
      intro h1
      have hd := (hζ.pow_eq_one_iff_dvd _).mp h1
      obtain ⟨m, hm⟩ := hd
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · interval_cases m <;> omega
      · have := Nat.mul_le_mul_left Q h2
        omega
    have hs := geom_sum_mul (ζ ^ (l + (Q - k))) Q
    rw [← pow_mul, mul_comm _ Q, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at hs
    exact (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hne)

theorem coeff_pow_mem_of_isIntegral (O : ValuationSubring K) (hO : ∀ c : ℂ, algebraMap ℂ K c ∈ O)
    (z : K) {Q : ℕ} (hQ : 0 < Q) (a : ℕ → K)
    (h : IsIntegral O (∑ k ∈ Finset.range Q,
      AdjoinRoot.of (X ^ Q - C z : K[X]) (a k) * AdjoinRoot.root (X ^ Q - C z : K[X]) ^ k)) :
    ∀ k < Q, z ^ k * a k ^ Q ∈ O := by
  intro k hk
  set g : K[X] := X ^ Q - C z with hg
  have hroot : AdjoinRoot.root g ^ Q = AdjoinRoot.of g z := by
    have := AdjoinRoot.eval₂_root g
    simp only [hg, eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.mp this
  have hQ0 : Q ≠ 0 := hQ.ne'
  set ζ : K := algebraMap ℂ K (Complex.exp (2 * Real.pi * Complex.I / Q)) with hζdef
  have hζ : IsPrimitiveRoot ζ Q :=
    (Complex.isPrimitiveRoot_exp Q hQ0).map_of_injective (algebraMap ℂ K).injective
  have hζO : ∀ n : ℕ, ζ ^ n ∈ O := fun n => by
    rw [hζdef, ← map_pow]; exact hO _
  -- the Fourier sum
  have hS : IsIntegral O (∑ j ∈ Finset.range Q, AdjoinRoot.of g (ζ ^ (j * (Q - k))) *
      ∑ l ∈ Finset.range Q, AdjoinRoot.of g (a l * (ζ ^ j) ^ l) * AdjoinRoot.root g ^ l) := by
    refine IsIntegral.sum _ fun j _ => IsIntegral.mul (fourierA_isIntegral_of O g _ (hζO _)) ?_
    exact fourierA_twist_isIntegral O z Q a h (ζ ^ j) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  have hSeq : (∑ j ∈ Finset.range Q, AdjoinRoot.of g (ζ ^ (j * (Q - k))) *
      ∑ l ∈ Finset.range Q, AdjoinRoot.of g (a l * (ζ ^ j) ^ l) * AdjoinRoot.root g ^ l)
      = AdjoinRoot.of g (a k * Q) * AdjoinRoot.root g ^ k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l ∈ Finset.range Q, (∑ j ∈ Finset.range Q, AdjoinRoot.of g (ζ ^ (j * (Q - k))) *
        (AdjoinRoot.of g (a l * (ζ ^ j) ^ l) * AdjoinRoot.root g ^ l))
        = AdjoinRoot.of g (a l * if l = k then (Q : K) else 0) * AdjoinRoot.root g ^ l := by
      intro l hl
      rw [← fourierA_geom ζ hζ (Finset.mem_range.mp hl) hk, Finset.mul_sum, map_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [hlk]
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
  rw [hSeq] at hS
  have hP := hS.pow Q
  have hPeq : (AdjoinRoot.of g (a k * Q) * AdjoinRoot.root g ^ k) ^ Q
      = AdjoinRoot.of g ((Q : K) ^ Q * (z ^ k * a k ^ Q)) := by
    rw [mul_pow, ← pow_mul, mul_comm k Q, pow_mul, hroot, ← map_pow, ← map_pow, ← map_mul]
    congr 1; ring
  rw [hPeq] at hP
  have hinj : Function.Injective (AdjoinRoot.of g) :=
    AdjoinRoot.of.injective_of_degree_ne_zero (by
      rw [hg, degree_X_pow_sub_C hQ z]; exact_mod_cast hQ0)
  have hK : IsIntegral O ((Q : K) ^ Q * (z ^ k * a k ^ Q)) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom O K (AdjoinRoot g)) hinj).mp hP
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hK
  have hc : ((Q : ℂ) ^ Q) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hQ0)
  have key : z ^ k * a k ^ Q
      = algebraMap ℂ K (((Q : ℂ) ^ Q)⁻¹) * ((Q : K) ^ Q * (z ^ k * a k ^ Q)) := by
    have : algebraMap ℂ K (((Q : ℂ) ^ Q)⁻¹) * (Q : K) ^ Q = 1 := by
      rw [← map_natCast (algebraMap ℂ K) Q, ← map_pow, ← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [← mul_assoc, this, one_mul]
  rw [key, ← hy]
  exact O.mul_mem _ _ (hO _) y.2

end CirclePlan.Curve
