/-
Angular separation in ZMod p (step S12 of PROOF-OUTLINE; working note DENSITY (3) and
COVARIANCE "Angular separation", proved here directly from `Prop211`).

For a nontrivial character `x ↦ e(kx/p)`, the images of `A` and `B` (two members of an
extremal failure) cannot lie in two closed arcs of half-angles `θA, θB` with `θA + θB < π`
(total angular length `< 2π`).
-/
import LowDensity.Density

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- The character `x ↦ e(k x / p)` of `ZMod p`. -/
noncomputable def chi (k x : ZMod p) : ℂ := ZMod.stdAddChar (k * x)

theorem cos_ge_near (t θ : ℝ) (hθ0 : 0 ≤ θ)
    (h : Real.cos θ ≤ Real.cos t) : ∃ m : ℤ, |t - 2 * Real.pi * m| ≤ θ := by
  have h2 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  refine ⟨toIocDiv h2 (-Real.pi) t, ?_⟩
  have hmem := toIocMod_mem_Ioc h2 (-Real.pi) t
  have hs : toIocMod h2 (-Real.pi) t = t - 2 * Real.pi * (toIocDiv h2 (-Real.pi) t) := by
    rw [toIocMod, zsmul_eq_mul]; ring
  rw [← hs]
  set s := toIocMod h2 (-Real.pi) t with hsdef
  have hcos : Real.cos s = Real.cos t := by
    rw [hs, mul_comm]
    simpa using Real.cos_sub_int_mul_two_pi t (toIocDiv h2 (-Real.pi) t)
  by_contra hlt
  rw [not_le] at hlt
  have habs : |s| ≤ Real.pi := by
    rw [abs_le]; constructor <;> [linarith [hmem.1]; linarith [hmem.2]]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0 habs hlt
  rw [Real.cos_abs, hcos] at this
  linarith

theorem chi_re (k x : ZMod p) (u : ℂ) (hu : ‖u‖ = 1) :
    ((starRingEnd ℂ) u * chi k x).re =
      Real.cos (2 * Real.pi * ((k * x).val : ℝ) / p - Complex.arg u) := by
  have hu0 : u ≠ 0 := by
    intro h; rw [h] at hu; simp at hu
  have hc := Complex.cos_arg hu0
  have hs := Complex.sin_arg u
  rw [hu] at hc hs
  simp only [div_one] at hc hs
  have hw : chi k x = Complex.exp (((2 * Real.pi * ((k * x).val : ℝ) / p : ℝ) : ℂ) * Complex.I) := by
    unfold chi
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  rw [hw, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_sub, hc, hs]
  simp
  ring

/-- A set whose character image lies in a closed arc of half-angle `θ` (centre `u`, `|u| = 1`)
lies in a progression with difference `k⁻¹` having at most `θ p / π + 1` terms. -/
theorem arc_cover (k : ZMod p) (hk : k ≠ 0) (X : Finset (ZMod p)) (u : ℂ) (hu : ‖u‖ = 1)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi)
    (hX : ∀ x ∈ X, Real.cos θ ≤ ((starRingEnd ℂ) u * chi k x).re) :
    ∃ (a : ZMod p) (n : ℕ), (n : ℝ) ≤ θ * p / Real.pi + 1 ∧
      X ⊆ (Finset.range n).image (fun i : ℕ => a + (i : ZMod p) * k⁻¹) := by
  have hpi := Real.pi_pos
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set φ := Complex.arg u with hφ
  set lo : ℝ := p * (φ - θ) / (2 * Real.pi) with hlo
  set hi : ℝ := p * (φ + θ) / (2 * Real.pi) with hhi
  have hdiff : hi - lo = θ * p / Real.pi := by
    rw [hlo, hhi]; field_simp; ring
  refine ⟨k⁻¹ * ((⌈lo⌉ : ℤ) : ZMod p), (⌊hi⌋ - ⌈lo⌉ + 1).toNat, ?_, ?_⟩
  · rcases le_or_gt (⌊hi⌋ - ⌈lo⌉ + 1) 0 with h | h
    · rw [Int.toNat_of_nonpos h]
      have : 0 ≤ θ * p / Real.pi := by positivity
      simp only [Nat.cast_zero]; linarith
    · have hc : (((⌊hi⌋ - ⌈lo⌉ + 1).toNat : ℤ) : ℝ) = ((⌊hi⌋ - ⌈lo⌉ + 1 : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg h.le]
      rw [Int.cast_natCast] at hc
      rw [hc]
      push_cast
      linarith [Int.floor_le hi, Int.le_ceil lo]
  · intro x hx
    have h1 := hX x hx
    rw [chi_re k x u hu] at h1
    obtain ⟨m, hm⟩ := cos_ge_near _ θ hθ0 h1
    rw [abs_le] at hm
    set j := (k * x).val with hj
    set J : ℤ := (j : ℤ) - p * m with hJ
    have hJr : (J : ℝ) = (j : ℝ) - p * m := by rw [hJ]; push_cast; ring
    have e1 : 2 * Real.pi * (j : ℝ) / p - φ - 2 * Real.pi * m
        = 2 * Real.pi * (J : ℝ) / p - φ := by
      rw [hJr]; field_simp; ring
    rw [e1] at hm
    have hJlo : lo ≤ J := by
      rw [hlo, div_le_iff₀ (by positivity)]
      have := hm.1
      have h3 : φ - θ ≤ 2 * Real.pi * (J : ℝ) / p := by linarith
      rw [le_div_iff₀ hp] at h3
      linarith
    have hJhi : (J : ℝ) ≤ hi := by
      rw [hhi, le_div_iff₀ (by positivity)]
      have h3 : 2 * Real.pi * (J : ℝ) / p ≤ φ + θ := by linarith [hm.2]
      rw [div_le_iff₀ hp] at h3
      linarith
    have c1 : ⌈lo⌉ ≤ J := Int.ceil_le.mpr hJlo
    have c2 : J ≤ ⌊hi⌋ := Int.le_floor.mpr hJhi
    have hkx : k * x = ((J : ℤ) : ZMod p) := by
      rw [hJ]; push_cast
      rw [hj, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
    rw [Finset.mem_image]
    refine ⟨(J - ⌈lo⌉).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    have hi' : (((J - ⌈lo⌉).toNat : ℕ) : ZMod p) = ((J - ⌈lo⌉ : ℤ) : ZMod p) := by
      have := Int.toNat_of_nonneg (sub_nonneg.mpr c1)
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) this
    show k⁻¹ * ((⌈lo⌉ : ℤ) : ZMod p) + (((J - ⌈lo⌉).toNat : ℕ) : ZMod p) * k⁻¹ = x
    rw [hi']
    push_cast
    have : k⁻¹ * ((⌈lo⌉ : ℤ) : ZMod p) + (((J : ℤ) : ZMod p) - ((⌈lo⌉ : ℤ) : ZMod p)) * k⁻¹
        = k⁻¹ * ((J : ℤ) : ZMod p) := by ring
    rw [this, ← hkx, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

/-- S12: angular separation for two members of an extremal failure. -/
theorem Extremal.no_arcs {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (k : ZMod p) (hk : k ≠ 0) (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (θA θB : ℝ) (hA0 : 0 ≤ θA) (hB0 : 0 ≤ θB) (hsum : θA + θB < Real.pi)
    (hA : ∀ x ∈ A, Real.cos θA ≤ ((starRingEnd ℂ) u * chi k x).re)
    (hB : ∀ y ∈ B, Real.cos θB ≤ ((starRingEnd ℂ) v * chi k y).re) : False := by
  have hpi := Real.pi_pos
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨a, n, hn, hAn⟩ := arc_cover k hk A u hu θA hA0 (by linarith) hA
  obtain ⟨b, m, hm, hBm⟩ := arc_cover k hk B v hv θB hB0 (by linarith) hB
  have hlt : ((n + m : ℕ) : ℝ) < ((p + 2 : ℕ) : ℝ) := by
    push_cast
    have : θA * p / Real.pi + θB * p / Real.pi < p := by
      rw [← add_div, div_lt_iff₀ hpi, ← add_mul, mul_comm]
      exact mul_lt_mul_of_pos_left hsum hp
    linarith
  have hnm : n + m ≤ p + 1 := by
    have : n + m < p + 2 := by exact_mod_cast hlt
    omega
  have hbad := h.rotate.rotate.bad
  exact hbad.2 (P C A B hbad.1 ⟨k⁻¹, inv_ne_zero hk, a, b, n, m, hnm, hAn, hBm⟩)

end LowDensity

#print axioms LowDensity.Extremal.no_arcs
#print axioms LowDensity.arc_cover
