import Mathlib

/-!
# Sparse polynomials vanish to low order at `1` in characteristic `p`

Two lemmas used in the proof of Chebotarev's theorem on prime Fourier minors
(`P/Poly/PrimeMinors.lean`, UNCLEAR U13, MISSING M12c):

* `CirclePlan.Poly.not_pow_card_support_dvd`: over an integral domain of characteristic `p`,
  a nonzero polynomial of degree `< p` with `k` nonzero coefficients is not divisible by
  `(X - 1)^k`.
* `CirclePlan.Poly.exists_eq_pow_smul_not_dvd`: in a Noetherian domain, a nonzero vector can be
  written `π^k • w` with some entry of `w` not divisible by the non-unit `π` (Krull intersection).
-/

open Polynomial

namespace CirclePlan.Poly

/-- Coefficients of `X * f' - m f`. -/
theorem coeff_X_mul_derivative_sub {F : Type*} [CommRing F] (f : F[X]) (m b : ℕ) :
    (X * derivative f - C (m : F) * f).coeff b = f.coeff b * ((b : F) - m) := by
  rw [coeff_sub, coeff_C_mul]
  rcases b with _ | b
  · simp [mul_comm]
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- **Multiplicity at one of a sparse polynomial.** Over an integral domain of characteristic `p`,
a nonzero polynomial of degree `< p` is not divisible by `(X - 1) ^ (number of its terms)`. -/
theorem not_pow_card_support_dvd {F : Type*} [CommRing F] [IsDomain F] (p : ℕ) [CharP F p]
    {f : F[X]} (hf : f ≠ 0) (hdeg : f.natDegree < p) :
    ¬ (X - C 1 : F[X]) ^ f.support.card ∣ f := by
  suffices H : ∀ k (f : F[X]), f.support.card = k → f ≠ 0 → f.natDegree < p →
      ¬ (X - C 1 : F[X]) ^ k ∣ f from H _ f rfl hf hdeg
  intro k
  induction k with
  | zero =>
    intro f hk hf _ _
    exact hf (card_support_eq_zero.mp hk)
  | succ k ih =>
    intro f hk hf hdeg hdvd
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨b, c, hc, rfl⟩ := card_support_eq_one.mp hk
      have h1 : (X - C 1 : F[X]) ∣ C c * X ^ b := by simpa using hdvd
      rw [dvd_iff_isRoot] at h1
      simp [IsRoot] at h1
      exact hc h1
    · set m := f.natTrailingDegree
      set g := X * derivative f - C (m : F) * f with hg
      have hm : m ∈ f.support := natTrailingDegree_mem_support_of_ne_zero hf
      have hsupp : g.support = f.support.erase m := by
        ext b
        simp only [mem_support_iff, Finset.mem_erase, ne_eq, hg, coeff_X_mul_derivative_sub]
        constructor
        · intro h
          refine ⟨?_, fun h0 => h (by simp [h0])⟩
          rintro rfl
          exact h (by simp [m])
        · rintro ⟨hbm, hb⟩
          have hb' : b ∈ f.support := mem_support_iff.mpr hb
          have h1 : m ≤ b := natTrailingDegree_le_of_mem_supp b hb'
          have h2 : b ≤ f.natDegree := le_natDegree_of_mem_supp b hb'
          have hcast : ((b : F) - m) = ((b - m : ℕ) : F) := by
            rw [Nat.cast_sub h1]
          rw [hcast]
          refine mul_ne_zero hb ?_
          rw [Ne, CharP.cast_eq_zero_iff F p]
          intro hdv
          have hpos : 0 < b - m := by omega
          have := Nat.le_of_dvd hpos hdv
          omega
      have hgcard : g.support.card = k := by
        rw [hsupp, Finset.card_erase_of_mem hm, hk]; rfl
      have hg0 : g ≠ 0 := by
        intro h0
        rw [h0, support_zero, Finset.card_empty] at hgcard
        omega
      have hgdeg : g.natDegree < p := by
        have := natDegree_mem_support_of_ne_zero hg0
        rw [hsupp] at this
        exact lt_of_le_of_lt (le_natDegree_of_mem_supp _ (Finset.mem_of_mem_erase this)) hdeg
      apply ih g hgcard hg0 hgdeg
      have hd : (X - C 1 : F[X]) ^ k ∣ derivative f := by
        simpa using pow_sub_one_dvd_derivative_of_pow_dvd hdvd
      exact dvd_sub (dvd_mul_of_dvd_right hd _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.le_succ k)).trans hdvd) _)

/-- **Normalising a vector at a prime element** (Krull intersection theorem). -/
theorem exists_eq_pow_smul_not_dvd {O : Type*} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    {π : O} (hπ : ¬ IsUnit π) {ι : Type*} [Finite ι] {v : ι → O} (hv : v ≠ 0) :
    ∃ (k : ℕ) (w : ι → O), v = π ^ k • w ∧ ∃ j, ¬ π ∣ w j := by
  classical
  obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hI : Ideal.span {π} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  have hK := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {π}) hI
  have hex : ∃ i, ¬ ∀ j, π ^ i ∣ v j := by
    by_contra h
    push Not at h
    apply hj0
    have : v j0 ∈ ⨅ i : ℕ, Ideal.span {π} ^ i := by
      rw [Submodule.mem_iInf]
      intro i
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact h i j0
    rwa [hK, Ideal.mem_bot] at this
  set i := Nat.find hex with hi
  have hi0 : i ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hi, h0] at this
    exact this (fun j => by simp)
  have hprev : ∀ j, π ^ (i - 1) ∣ v j := by
    have := Nat.find_min hex (show i - 1 < i by omega)
    push Not at this
    exact this
  choose w hw using hprev
  refine ⟨i - 1, w, funext fun j => by simp [hw j], ?_⟩
  by_contra h
  push Not at h
  apply Nat.find_spec hex
  intro j
  rw [← hi, hw j]
  obtain ⟨c, hc⟩ := h j
  rw [hc, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
  exact dvd_mul_right _ _

end CirclePlan.Poly
