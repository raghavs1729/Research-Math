import P.Claim4.Sections
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum

/-!
# Discrete Fourier facts on the grid (for the section spaces)

* `zeta_pow_self`, `zeta_zpow_eq_of_dvd`: `ζ^Q = 1`, integer powers of `ζ` depend on the exponent mod `Q`;
* `sum_zeta_zpow`: `∑ₙ ζ^{n k} = Q` if `Q ∣ k`, else `0`;
* `coefOf_fourierOn`: the digit coefficients of `∑_{u ∈ X0} g_u ζ^{n u}` are the `g_u` (Fourier inversion);
* `sum_coefOf_eq`: an element of `V_{X0}` is reproduced by its digit coefficients over any set of integer digits
  that maps bijectively onto `X0`.
-/

open Finset

noncomputable section

namespace Circle

variable {Q : ℕ} [NeZero Q]

theorem zeta_isPrimitiveRoot : IsPrimitiveRoot (zeta Q) Q := by
  have := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
  simpa [zeta] using this

theorem zeta_ne_zero' : zeta Q ≠ 0 := Complex.exp_ne_zero _

theorem zeta_pow_self : zeta Q ^ Q = 1 := zeta_isPrimitiveRoot.pow_eq_one

theorem zeta_zpow_eq_one_iff (k : ℤ) : zeta Q ^ k = 1 ↔ (Q : ℤ) ∣ k :=
  zeta_isPrimitiveRoot.zpow_eq_one_iff_dvd k

theorem zeta_zpow_eq_of_dvd {a b : ℤ} (h : (Q : ℤ) ∣ a - b) : zeta Q ^ a = zeta Q ^ b := by
  have h1 := (zeta_zpow_eq_one_iff (Q := Q) (a - b)).2 h
  rw [zpow_sub₀ zeta_ne_zero'] at h1
  exact (div_eq_one_iff_eq (zpow_ne_zero _ zeta_ne_zero')).1 h1

/-- sums over `ZMod Q` as sums over `range Q` -/
theorem sum_zmod_val (F : ℕ → ℂ) : ∑ n : ZMod Q, F n.val = ∑ i ∈ range Q, F i := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne Q)
  exact Fin.sum_univ_eq_sum_range F (q + 1)

/-- **orthogonality** -/
theorem sum_zeta_zpow (k : ℤ) :
    ∑ n : ZMod Q, zeta Q ^ ((n.val : ℤ) * k) = if (Q : ℤ) ∣ k then (Q : ℂ) else 0 := by
  have e : ∀ n : ZMod Q, zeta Q ^ ((n.val : ℤ) * k) = (zeta Q ^ k) ^ n.val := fun n => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  simp only [e]
  rw [sum_zmod_val (fun i => (zeta Q ^ k) ^ i)]
  split_ifs with h
  · rw [(zeta_zpow_eq_one_iff k).2 h]; simp
  · have hne : zeta Q ^ k ≠ 1 := fun h1 => h ((zeta_zpow_eq_one_iff k).1 h1)
    rw [geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm,
      (zeta_zpow_eq_one_iff _).2 (dvd_mul_right _ _), sub_self, zero_div]

/-- **Fourier inversion** on a digit set -/
theorem coefOf_fourierOn (X0 : Finset (ZMod Q)) (g : X0 → ℂ) (d : ℤ) :
    coefOf Q (fourierOn Q X0 g) d = ∑ u : X0, if u.1 = (d : ZMod Q) then g u else 0 := by
  rw [coefOf]
  simp only [fourierOn, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : ∀ n : ZMod Q, g u * zeta Q ^ (n.val * u.1.val) * zeta Q ^ (-((n.val : ℤ) * d)) =
      g u * zeta Q ^ ((n.val : ℤ) * ((u.1.val : ℤ) - d)) := fun n => by
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ zeta_ne_zero']
    congr 2; push_cast; ring
  simp only [e, ← Finset.mul_sum, sum_zeta_zpow]
  have hiff : (Q : ℤ) ∣ (u.1.val : ℤ) - d ↔ u.1 = (d : ZMod Q) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp [eq_comm]
  by_cases h : u.1 = (d : ZMod Q)
  · rw [if_pos (hiff.2 h), if_pos h]
    have hQ : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
    field_simp
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, mul_zero, mul_zero]

/-- **reconstruction**: digit coefficients over a set of integers mapping bijectively onto `X0` reproduce an
element of `V_{X0}` -/
theorem sum_coefOf_eq (X0 : Finset (ZMod Q)) (D : Finset ℤ) (hD : Set.InjOn (fun d : ℤ => (d : ZMod Q)) D)
    (hX : D.image (fun d : ℤ => (d : ZMod Q)) = X0) {f : ZMod Q → ℂ} (hf : f ∈ Vspace Q X0) (n : ZMod Q) :
    ∑ d ∈ D, coefOf Q f d * zeta Q ^ ((n.val : ℤ) * d) = f n := by
  obtain ⟨g, rfl⟩ := hf
  have hmem : ∀ d ∈ D, (d : ZMod Q) ∈ X0 := fun d hd => hX ▸ Finset.mem_image_of_mem _ hd
  have hc : ∀ d (hd : d ∈ D), coefOf Q (fourierOn Q X0 g) d = g ⟨(d : ZMod Q), hmem d hd⟩ := by
    intro d hd
    rw [coefOf_fourierOn, Finset.sum_eq_single ⟨(d : ZMod Q), hmem d hd⟩]
    · simp
    · intro u _ hu
      rw [if_neg]; intro h; exact hu (Subtype.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  set G : ZMod Q → ℂ := fun z => if h : z ∈ X0 then g ⟨z, h⟩ * zeta Q ^ (n.val * z.val) else 0
  have h1 : fourierOn Q X0 g n = ∑ z ∈ X0, G z := by
    simp only [fourierOn, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_coe_sort X0]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [G, u.2]
  have h2 : ∑ z ∈ X0, G z = ∑ d ∈ D, G (d : ZMod Q) := by
    conv_lhs => rw [← hX]
    exact Finset.sum_image hD
  rw [h1, h2]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hc d hd]
  simp only [G, dif_pos (hmem d hd)]
  congr 1
  rw [← zpow_natCast]
  apply zeta_zpow_eq_of_dvd
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  simp

end Circle
