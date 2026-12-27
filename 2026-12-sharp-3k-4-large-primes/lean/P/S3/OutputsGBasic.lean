import P.Circle.Grid
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.GeomSum

/-!
# Circle.OGrid — Grid/Basic — characters of `ZMod Q`, Fourier inversion, consecutive Vandermonde

* `zeta_prim`: `ζ` is a primitive `Q`-th root of unity.
* `sum_zmod`: a sum over `ZMod Q` of a function of `s.val` is a sum over `range Q`.
* `charSum`: `Σ_s ζ^{s k} = Q` if `Q ∣ k`, else `0`.
* `fourier_coeff`: inversion of `fourierOn`; `fourierOn_injective`, `finrank_Vspace`.
* `vandermonde_consec`: a polynomial combination `Σ_{n<R} c_n Z^n` vanishing at `ζ^w` for `R`
  distinct residues `w` is zero.
-/

open Complex Polynomial Finset

noncomputable section

namespace Circle.OGrid

variable (Q : ℕ) [NeZero Q]

theorem zeta_prim : IsPrimitiveRoot (zeta Q) Q := by
  unfold zeta; exact Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)

theorem zeta_ne_zero : zeta Q ≠ 0 := (zeta_prim Q).ne_zero (NeZero.ne Q)

theorem zeta_pow_mod (a : ℕ) : zeta Q ^ (a % Q) = zeta Q ^ a := by
  conv_rhs => rw [← Nat.mod_add_div a Q]
  rw [pow_add, pow_mul, (zeta_prim Q).pow_eq_one, one_pow, mul_one]

theorem zeta_pow_val (a : ℕ) : zeta Q ^ ((a : ZMod Q).val) = zeta Q ^ a := by
  rw [ZMod.val_natCast, zeta_pow_mod]

theorem zeta_pow_eq_of_cast {a b : ℕ} (h : (a : ZMod Q) = b) : zeta Q ^ a = zeta Q ^ b := by
  rw [← zeta_pow_val, h, zeta_pow_val]

/-- `ζ^{s.val * u.val}` is a character in each variable -/
theorem zeta_pow_val_mul_add (s u v : ZMod Q) :
    zeta Q ^ (s.val * (u + v).val) = zeta Q ^ (s.val * u.val) * zeta Q ^ (s.val * v.val) := by
  rw [← pow_add]
  apply zeta_pow_eq_of_cast
  push_cast
  simp only [ZMod.natCast_zmod_val]
  ring

theorem sum_zmod (F : ℕ → ℂ) : ∑ s : ZMod Q, F s.val = ∑ n ∈ range Q, F n := by
  apply Finset.sum_nbij (fun s : ZMod Q => s.val)
  · intro s _; simp [ZMod.val_lt]
  · intro a _ b _ h; exact ZMod.val_injective Q h
  · intro n hn
    refine ⟨(n : ZMod Q), by simp, ?_⟩
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hn)]
  · intro _ _; rfl

theorem charSum (k : ℕ) :
    ∑ s : ZMod Q, zeta Q ^ (s.val * k) = if (k : ZMod Q) = 0 then (Q : ℂ) else 0 := by
  rw [sum_zmod Q (fun n => zeta Q ^ (n * k))]
  split_ifs with h
  · rw [ZMod.natCast_eq_zero_iff] at h
    obtain ⟨j, rfl⟩ := h
    have : ∀ n, zeta Q ^ (n * (Q * j)) = 1 := by
      intro n
      rw [mul_comm, mul_assoc, pow_mul, (zeta_prim Q).pow_eq_one, one_pow]
    simp [this]
  · have hne : zeta Q ^ k ≠ 1 := by
      rwa [Ne, (zeta_prim Q).pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff]
    simp_rw [mul_comm _ k, pow_mul]
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, (zeta_prim Q).pow_eq_one, one_pow,
      sub_self, zero_div]

/-- character orthogonality on `ZMod Q` -/
theorem charSum_zmod (u : ZMod Q) :
    ∑ s : ZMod Q, zeta Q ^ (s.val * u.val) = if u = 0 then (Q : ℂ) else 0 := by
  rw [charSum, ZMod.natCast_zmod_val]

/-- extension by zero of a coefficient vector on a digit set -/
def ext (X0 : Finset (ZMod Q)) (x : X0 → ℂ) (v : ZMod Q) : ℂ :=
  if h : v ∈ X0 then x ⟨v, h⟩ else 0

omit [NeZero Q] in
theorem fourierOn_apply (X0 : Finset (ZMod Q)) (x : X0 → ℂ) (s : ZMod Q) :
    fourierOn Q X0 x s = ∑ u : X0, x u * zeta Q ^ (s.val * u.1.val) := rfl

/-- `fourierOn` as a sum over all of `ZMod Q` -/
theorem fourierOn_eq_sum_ext (X0 : Finset (ZMod Q)) (x : X0 → ℂ) (s : ZMod Q) :
    fourierOn Q X0 x s = ∑ u : ZMod Q, ext Q X0 x u * zeta Q ^ (s.val * u.val) := by
  classical
  calc fourierOn Q X0 x s = ∑ u : X0, ext Q X0 x u.1 * zeta Q ^ (s.val * u.1.val) := by
        rw [fourierOn_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [ext, u.2]
    _ = ∑ u ∈ X0, ext Q X0 x u * zeta Q ^ (s.val * u.val) :=
        Finset.sum_coe_sort X0 (fun u => ext Q X0 x u * zeta Q ^ (s.val * u.val))
    _ = _ := Finset.sum_subset (subset_univ _) (fun u _ hu => by simp [ext, hu])

/-- **Fourier inversion** -/
theorem fourier_coeff (X0 : Finset (ZMod Q)) (x : X0 → ℂ) (v : ZMod Q) :
    ∑ s : ZMod Q, fourierOn Q X0 x s * zeta Q ^ (s.val * (-v).val) = Q * ext Q X0 x v := by
  simp_rw [fourierOn_eq_sum_ext, Finset.sum_mul, mul_assoc, ← zeta_pow_val_mul_add]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, charSum_zmod]
  rw [Finset.sum_eq_single v]
  · simp [mul_comm]
  · intro b _ hb
    have : b + -v ≠ 0 := by rwa [Ne, add_neg_eq_zero]
    simp [this]
  · simp

theorem fourierOn_injective (X0 : Finset (ZMod Q)) : Function.Injective (fourierOn Q X0) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext u
  have h := fourier_coeff Q X0 x u.1
  rw [hx] at h
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ext, u.2, dite_true] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast NeZero.ne Q)

theorem finrank_Vspace (X0 : Finset (ZMod Q)) : Module.finrank ℂ (Vspace Q X0) = X0.card := by
  rw [Vspace, LinearMap.finrank_range_of_inj (fourierOn_injective Q X0)]
  simp

/-- **consecutive Vandermonde**: `Σ_{n<R} c_n (ζ^w)^n = 0` at `R` distinct residues forces `c = 0` -/
theorem vandermonde_consec (R : ℕ) (c : ℕ → ℂ) (W : Finset (ZMod Q)) (hW : R ≤ W.card)
    (h : ∀ w ∈ W, ∑ n ∈ range R, c n * zeta Q ^ (n * w.val) = 0) : ∀ n < R, c n = 0 := by
  classical
  intro n hn
  set p : ℂ[X] := ∑ n ∈ range R, C (c n) * X ^ n
  have hp : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (W.image fun w => zeta Q ^ w.val)
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
      rw [← h w hw]
      simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← pow_mul, mul_comm, mul_comm w.val, mul_comm]
    · rw [card_image_of_injOn]
      · calc p.natDegree ≤ R - 1 := by
              apply natDegree_sum_le_of_forall_le
              intro k hk
              exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hk; omega)
          _ < R := by omega
          _ ≤ W.card := hW
      · intro a _ b _ hab
        exact ZMod.val_injective Q ((zeta_prim Q).pow_inj (ZMod.val_lt a) (ZMod.val_lt b) hab)
  have := congrArg (fun q => q.coeff n) hp
  simpa [p, finsetSum_coeff, coeff_C_mul_X_pow, hn] using this

end Circle.OGrid
