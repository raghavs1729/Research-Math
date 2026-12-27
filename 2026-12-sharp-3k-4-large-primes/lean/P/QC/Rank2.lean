import Mathlib

/-!
# QC/Rank2 — products of linear forms (Q22, last step of prop:w3-short)

Over `k[T]` (`k` a field of characteristic zero), with `w, v` constant: if
`(u·a)(v·a) = (w·a)(z·a)` for every constant vector `a`, and `w, v` are independent (or the index set is a
point and `v ≠ 0`), then `u = g w` and `z = g v` for one `g ∈ k[T]`.
-/

open Polynomial Finset

noncomputable section

namespace Circle.QC

variable {k : Type*} [Field k] [CharZero k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- dot products with constants -/
def dotC (u : ι → k[X]) (a : ι → k) : k[X] := ∑ x, u x * C (a x)

theorem dotC_single (u : ι → k[X]) (x : ι) (t : k) : dotC u (Pi.single x t) = u x * C t := by
  simp only [dotC]
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem dotC_add (u : ι → k[X]) (a b : ι → k) : dotC u (a + b) = dotC u a + dotC u b := by
  simp only [dotC, Pi.add_apply, C_add, mul_add, Finset.sum_add_distrib]

theorem dotC_smul (u : ι → k[X]) (t : k) (a : ι → k) : dotC u (t • a) = C t * dotC u a := by
  simp only [dotC, Pi.smul_apply, smul_eq_mul, C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem dotC_sub (u : ι → k[X]) (a b : ι → k) : dotC u (a - b) = dotC u a - dotC u b := by
  simp only [dotC, Pi.sub_apply, C_sub, mul_sub, Finset.sum_sub_distrib]

/-- **the factorization step** -/
theorem rank2 (u z : ι → k[X]) (w v : ι → k)
    (hq : ∀ a : ι → k, dotC u a * dotC (fun x => C (v x)) a = dotC (fun x => C (w x)) a * dotC z a)
    (x0 : ι) (hw0 : w x0 ≠ 0)
    (hgen : (∃ y0, w x0 * v y0 - w y0 * v x0 ≠ 0) ∨ (Subsingleton ι ∧ v x0 ≠ 0)) :
    ∃ g : k[X], (∀ x, u x = g * C (w x)) ∧ ∀ x, z x = g * C (v x) := by
  rcases hgen with ⟨y0, hδ⟩ | ⟨hsub, hv0⟩
  · set δ := w x0 * v y0 - w y0 * v x0
    -- vectors killing `w`
    set A : ι → ι → k := fun x => Pi.single x0 (w x) - Pi.single x (w x0)
    have hA_w : ∀ x, dotC (fun x => C (w x)) (A x) = 0 := by
      intro x
      simp only [A, dotC_sub, dotC_single, ← C_mul]
      rw [mul_comm]; simp
    have hA_v : ∀ x, dotC (fun x => C (v x)) (A x) = C (v x0 * w x - v x * w x0) := by
      intro x
      simp only [A, dotC_sub, dotC_single, ← C_mul, ← C_sub]
    have hA_u : ∀ x, dotC u (A x) = u x0 * C (w x) - u x * C (w x0) := by
      intro x; simp only [A, dotC_sub, dotC_single]
    -- `(u·a)(v·a) = 0` when `w·a = 0`
    have hkill : ∀ a, dotC (fun x => C (w x)) a = 0 → dotC u a * dotC (fun x => C (v x)) a = 0 := by
      intro a ha; rw [hq a, ha, zero_mul]
    have hy0 : dotC u (A y0) = 0 := by
      have := hkill (A y0) (hA_w y0)
      rw [hA_v] at this
      refine (mul_eq_zero.1 this).resolve_right ?_
      intro h; rw [C_eq_zero] at h; apply hδ; linear_combination -h
    have hux : ∀ x, u x0 * C (w x) = u x * C (w x0) := by
      intro x
      have hAx := hA_u x
      have key : ∀ t : k, (C t * dotC u (A x)) * (C (v x0 * w y0 - v y0 * w x0) +
          C t * dotC (fun x => C (v x)) (A x)) = 0 := by
        intro t
        have hw : dotC (fun x => C (w x)) (A y0 + t • A x) = 0 := by
          rw [dotC_add, dotC_smul, hA_w, hA_w, mul_zero, add_zero]
        have := hkill _ hw
        rw [dotC_add, dotC_smul, dotC_add, dotC_smul, hy0, zero_add, hA_v y0] at this
        exact this
      have h1 := key 1
      have h2 := key (-1)
      rw [C_1, one_mul, one_mul] at h1
      rw [C_neg, C_1, neg_one_mul, neg_one_mul] at h2
      by_contra hne
      have hne' : dotC u (A x) ≠ 0 := by rw [hAx]; exact sub_ne_zero.2 hne
      have e1 := (mul_eq_zero.1 h1).resolve_left hne'
      have e2 := (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 hne')
      have : (2 : k[X]) * C (v x0 * w y0 - v y0 * w x0) = 0 := by linear_combination e1 + e2
      rw [show (2 : k[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul, C_eq_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact two_ne_zero h
      · exact hδ (by linear_combination -h)
    set g : k[X] := C ((w x0)⁻¹) * u x0
    have hu : ∀ x, u x = g * C (w x) := by
      intro x
      have := hux x
      apply mul_left_cancel₀ (C_ne_zero.2 hw0)
      simp only [g]
      rw [show C (w x0) * (C ((w x0)⁻¹) * u x0 * C (w x)) = (C (w x0) * C ((w x0)⁻¹)) * (u x0 * C (w x)) by ring,
        ← C_mul, mul_inv_cancel₀ hw0, C_1, one_mul, this, mul_comm]
    refine ⟨g, hu, ?_⟩
    -- `z = g v`
    set r : ι → k[X] := fun x => z x - g * C (v x)
    have hr : ∀ a, dotC (fun x => C (w x)) a * dotC r a = 0 := by
      intro a
      have := hq a
      have hdu : dotC u a = g * dotC (fun x => C (w x)) a := by
        simp only [dotC, hu, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      have hdr : dotC r a = dotC z a - g * dotC (fun x => C (v x)) a := by
        simp only [dotC, r, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun x _ => by ring
      rw [hdr]
      rw [hdu] at this
      linear_combination -this
    have hr0 : r x0 = 0 := by
      have := hr (Pi.single x0 1)
      simp only [dotC_single, C_1, mul_one] at this
      exact (mul_eq_zero.1 this).resolve_left (C_ne_zero.2 hw0)
    intro x
    have hrx : r x = 0 := by
      by_cases hx : x = x0
      · rw [hx]; exact hr0
      by_cases h1 : w x0 + w x = 0
      · have := hr (Pi.single x0 1 + Pi.single x 2)
        rw [dotC_add, dotC_add, dotC_single, dotC_single, dotC_single, dotC_single, hr0] at this
        simp only [C_1, mul_one, zero_add] at this
        have hne : C (w x0) + C (w x) * C 2 ≠ (0 : k[X]) := by
          rw [← C_mul, ← C_add]
          intro h; rw [C_eq_zero] at h; apply hw0
          have : w x = - w x0 := by linear_combination h1
          rw [this] at h; linear_combination -h
        have := (mul_eq_zero.1 this).resolve_left hne
        rw [mul_eq_zero] at this
        rcases this with h | h
        · exact h
        · exact absurd (C_eq_zero.1 h) two_ne_zero
      · have := hr (Pi.single x0 1 + Pi.single x 1)
        rw [dotC_add, dotC_add, dotC_single, dotC_single, dotC_single, dotC_single, hr0] at this
        simp only [C_1, mul_one, zero_add] at this
        refine (mul_eq_zero.1 this).resolve_left ?_
        rw [← C_add]; intro h; exact h1 (C_eq_zero.1 h)
    simp only [r] at hrx
    exact sub_eq_zero.1 hrx
  · -- the index set is a point
    have hall : ∀ x, x = x0 := fun x => Subsingleton.elim x x0
    have := hq (Pi.single x0 1)
    simp only [dotC_single, C_1, mul_one] at this
    set g : k[X] := C ((v x0)⁻¹) * z x0
    have hz : z x0 = g * C (v x0) := by
      simp only [g]
      rw [mul_comm (C _) (z x0), mul_assoc, ← C_mul, inv_mul_cancel₀ hv0, C_1, mul_one]
    refine ⟨g, fun x => ?_, fun x => by rw [hall x]; exact hz⟩
    rw [hall x]
    apply mul_right_cancel₀ (C_ne_zero.2 hv0)
    rw [this, hz]; ring

end Circle.QC
