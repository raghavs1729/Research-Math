/-
Lemmas 6.1–6.3 of `largeprime/T63-sizes.md`: zero triples of shifted unions, and a shift `d ≠ 0`
for which the trio has few triples summing to `-d`, `-2d`, `-3d` (Fourier pigeonhole).
No extremality.
-/
import LowDensity.LargePrime.Fourier

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-! ### Auxiliary lemmas -/

/-- A point of `X ∪ (X + d)` minus its shift (`0` if it lies in `X`, else `d`) lies in `X`. -/
theorem pig_shU_sub_mem {X : Finset (ZMod p)} {d x : ZMod p} (hx : x ∈ shU X d) :
    x - (if x ∈ X then 0 else d) ∈ X := by
  by_cases h : x ∈ X
  · simp [h]
  · simp only [h, ite_false]
    unfold shU at hx
    rcases Finset.mem_union.mp hx with h' | h'
    · exact absurd h' h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h'
      simpa using hy

/-- `e(k · 0 / p) = 1`. -/
theorem pig_chi_zero (k : ZMod p) : chi k 0 = 1 := by
  unfold chi; rw [mul_zero, AddChar.map_zero_eq_one]

/-- Fourier inversion for the triple count: `p F(t) = ∑_k Â(k) B̂(k) Ĉ(k) e(-kt/p)`. -/
theorem pig_trip_eq (A B C : Finset (ZMod p)) (t : ZMod p) :
    (p : ℂ) * (trip A B C t : ℂ) = ∑ k : ZMod p, fhat A k * fhat B k * fhat C k * chi k (-t) := by
  classical
  have h1 : ∀ k : ZMod p, fhat A k * fhat B k * fhat C k * chi k (-t) =
      ∑ x ∈ A ×ˢ B ×ˢ C, chi k (x.1 + x.2.1 + x.2.2 - t) := by
    intro k
    rw [show fhat A k * fhat B k * fhat C k * chi k (-t) =
      fhat C k * fhat B k * fhat A k * chi k (-t) by ring]
    simp only [fhat, Finset.sum_mul, Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [sub_eq_add_neg, chi_add, chi_add, chi_add]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [sum_chi_eq, sub_eq_zero]
  unfold trip
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- `p F(t) ≤ ∑_k |Â(k)| |e(-kt/p) - 1| |B̂(k)| |Ĉ(k)|` when `F(0) = 0`. -/
theorem pig_trip_norm (A B C : Finset (ZMod p)) (h0 : trip A B C 0 = 0) (t : ZMod p) :
    (p : ℝ) * (trip A B C t : ℝ) ≤
      ∑ k : ZMod p, ‖fhat A k‖ * ‖chi k (-t) - 1‖ * (‖fhat B k‖ * ‖fhat C k‖) := by
  have h1 := pig_trip_eq A B C t
  have h2 := pig_trip_eq A B C 0
  rw [h0, Nat.cast_zero, mul_zero, neg_zero] at h2
  have h3 : (p : ℂ) * (trip A B C t : ℂ) =
      ∑ k : ZMod p, fhat A k * fhat B k * fhat C k * (chi k (-t) - 1) := by
    rw [h1]
    have : ∑ k : ZMod p, fhat A k * fhat B k * fhat C k * (chi k (-t) - 1) =
        ∑ k : ZMod p, fhat A k * fhat B k * fhat C k * chi k (-t) -
          ∑ k : ZMod p, fhat A k * fhat B k * fhat C k * chi k 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pig_chi_zero]; ring
    rw [this, ← h2, sub_zero]
  have h4 : (p : ℝ) * (trip A B C t : ℝ) = ‖(p : ℂ) * (trip A B C t : ℂ)‖ := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  rw [h4, h3]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_mul, norm_mul, norm_mul]; ring

/-- `|X| ≤ p` for `X ⊆ ℤ/p`. -/
theorem pig_card_le (X : Finset (ZMod p)) : (X.card : ℝ) ≤ p := by
  have := (Finset.card_le_univ X).trans (ZMod.card p).le
  exact_mod_cast this

/-- If `|Â(k)| |e(-kt/p) - 1| ≤ c p` for all `k` and `F(0) = 0`, then `F(t) ≤ c p²`. -/
theorem pig_trip_le (A B C : Finset (ZMod p)) (h0 : trip A B C 0 = 0) (t : ZMod p) (c : ℝ)
    (hk : ∀ k : ZMod p, ‖fhat A k‖ * ‖chi k (-t) - 1‖ ≤ c * p) :
    (trip A B C t : ℝ) ≤ c * (p : ℝ) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := pig_trip_norm A B C h0 t
  have hB := pig_card_le B
  have hC := pig_card_le C
  have hBC : ∑ k : ZMod p, ‖fhat B k‖ * ‖fhat C k‖ ≤ (p : ℝ) ^ 2 := by
    have : ∀ k : ZMod p, ‖fhat B k‖ * ‖fhat C k‖ ≤ (‖fhat B k‖ ^ 2 + ‖fhat C k‖ ^ 2) / 2 := by
      intro k; nlinarith [sq_nonneg (‖fhat B k‖ - ‖fhat C k‖)]
    calc ∑ k : ZMod p, ‖fhat B k‖ * ‖fhat C k‖
        ≤ ∑ k : ZMod p, (‖fhat B k‖ ^ 2 + ‖fhat C k‖ ^ 2) / 2 :=
          Finset.sum_le_sum fun k _ => this k
      _ = ((p : ℝ) * B.card + p * C.card) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, sum_fhat_sq, sum_fhat_sq]
      _ ≤ (p : ℝ) ^ 2 := by nlinarith
  have h2 : ∑ k : ZMod p, ‖fhat A k‖ * ‖chi k (-t) - 1‖ * (‖fhat B k‖ * ‖fhat C k‖) ≤
      ∑ k : ZMod p, c * p * (‖fhat B k‖ * ‖fhat C k‖) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hk k) (by positivity)
  rw [← Finset.mul_sum] at h2
  have hc : 0 ≤ c * p := (le_trans (by positivity) (hk 0))
  have h3 : (p : ℝ) * trip A B C t ≤ (p : ℝ) * (c * p ^ 2) := by
    calc (p : ℝ) * trip A B C t ≤ c * p * ∑ k : ZMod p, ‖fhat B k‖ * ‖fhat C k‖ := h1.trans h2
      _ ≤ c * p * p ^ 2 := mul_le_mul_of_nonneg_left hBC hc
      _ = (p : ℝ) * (c * p ^ 2) := by ring
  exact le_of_mul_le_mul_left h3 hp0

/-- `e(kx/p) = exp(i · 2π (kx).val / p)`. -/
theorem pig_chi_exp (k x : ZMod p) :
    chi k x = Complex.exp (Complex.I * ((2 * Real.pi * ((k * x).val : ℝ) / p : ℝ) : ℂ)) := by
  unfold chi
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

/-- Chord ≤ arc: `|e^{ia} - e^{ib}| ≤ |a - b|`. -/
theorem pig_norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- `|e(k(y - x)/p) - 1| = |e(ky/p) - e(kx/p)|`. -/
theorem pig_norm_chi_sub_one (k x y : ZMod p) :
    ‖chi k (y - x) - 1‖ = ‖chi k y - chi k x‖ := by
  have e : x + (y - x) = y := by ring
  have h : chi k y - chi k x = chi k x * (chi k (y - x) - 1) := by
    rw [mul_sub, mul_one, ← chi_add, e]
  rw [h, norm_mul, norm_chi, one_mul]

/-- Telescoping: `|e(k(x + y)/p) - 1| ≤ |e(kx/p) - 1| + |e(ky/p) - 1|`. -/
theorem pig_chi_add_sub_one_le (k x y : ZMod p) :
    ‖chi k (x + y) - 1‖ ≤ ‖chi k x - 1‖ + ‖chi k y - 1‖ := by
  have h : chi k (x + y) - 1 = chi k x * (chi k y - 1) + (chi k x - 1) := by
    rw [chi_add]; ring
  rw [h]
  calc ‖chi k x * (chi k y - 1) + (chi k x - 1)‖
      ≤ ‖chi k x * (chi k y - 1)‖ + ‖chi k x - 1‖ := norm_add_le _ _
    _ = ‖chi k y - 1‖ + ‖chi k x - 1‖ := by rw [norm_mul, norm_chi, one_mul]
    _ = ‖chi k x - 1‖ + ‖chi k y - 1‖ := add_comm _ _

/-- `|e(kx/p) - 1| ≤ 2`. -/
theorem pig_norm_chi_sub_one_le_two (k x : ZMod p) : ‖chi k x - 1‖ ≤ 2 := by
  calc ‖chi k x - 1‖ ≤ ‖chi k x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_chi, norm_one]; norm_num

/-- Lemma 6.2 (simultaneous approximation): if `|K| ≤ m` and `M ^ m < p` then some `d ≠ 0` has
`|e(kd/p) - 1| < 2π/M` for all `k ∈ K`. -/
theorem pig_pigeonhole (K : Finset (ZMod p)) (M m : ℕ) (hM : 1 ≤ M) (hK : K.card ≤ m)
    (hp : M ^ m < p) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ k ∈ K, ‖chi k d - 1‖ < 2 * Real.pi / M := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let φ : ZMod p → (K → Fin M) := fun d k => ⟨M * (k.1 * d).val / p, by
    rw [Nat.div_lt_iff_lt_mul hp0]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by omega)⟩
  have hcard : Fintype.card (K → Fin M) < Fintype.card (ZMod p) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right hM hK) hp
  obtain ⟨x, y, hxy, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  refine ⟨y - x, sub_ne_zero.mpr (Ne.symm hxy), fun k hk => ?_⟩
  have hq : M * (k * x).val / p = M * (k * y).val / p := by
    exact congrArg Fin.val (congrFun hφ ⟨k, hk⟩)
  set u := (k * x).val with hu
  set v := (k * y).val with hv
  have h1 := Nat.div_mul_le_self (M * u) p
  have h2 := Nat.lt_div_mul_add (a := M * u) hp0
  have h3 := Nat.div_mul_le_self (M * v) p
  have h4 := Nat.lt_div_mul_add (a := M * v) hp0
  rw [hq] at h1 h2
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hR : (M : ℝ) * |(v : ℝ) - u| < p := by
    set Q := M * v / p * p
    have r1 : (Q : ℝ) ≤ (M : ℝ) * u := by exact_mod_cast h1
    have r2 : (M : ℝ) * u < Q + p := by exact_mod_cast h2
    have r3 : (Q : ℝ) ≤ (M : ℝ) * v := by exact_mod_cast h3
    have r4 : (M : ℝ) * v < Q + p := by exact_mod_cast h4
    have : |(M : ℝ) * v - M * u| < p := by
      rw [abs_sub_lt_iff]; constructor <;> linarith
    calc (M : ℝ) * |(v : ℝ) - u| = |(M : ℝ) * v - M * u| := by
          rw [← mul_sub, abs_mul, abs_of_pos hMR]
      _ < p := this
  rw [pig_norm_chi_sub_one, pig_chi_exp, pig_chi_exp, ← hu, ← hv]
  refine (pig_norm_exp_sub_exp_le _ _).trans_lt ?_
  have e : 2 * Real.pi * (v : ℝ) / p - 2 * Real.pi * (u : ℝ) / p =
      (2 * Real.pi / p) * ((v : ℝ) - u) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / p), div_mul_eq_mul_div,
    div_lt_div_iff₀ hpR hMR]
  have := mul_lt_mul_of_pos_left hR (by positivity : (0 : ℝ) < 2 * Real.pi)
  linarith

/-- The large spectrum `{k : |Â(k)| ≥ τ p}` has at most `m` elements when `τ² (m + 1) > 1`. -/
theorem pig_large_card (A : Finset (ZMod p)) (τ : ℝ) (hτ0 : 0 < τ) (m : ℕ)
    (hm : 1 < τ ^ 2 * (m + 1)) :
    ((Finset.univ : Finset (ZMod p)).filter (fun k => τ * p ≤ ‖fhat A k‖)).card ≤ m := by
  classical
  set K := (Finset.univ : Finset (ZMod p)).filter (fun k => τ * p ≤ ‖fhat A k‖) with hK
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : (K.card : ℝ) * (τ * p) ^ 2 ≤ ∑ k ∈ K, ‖fhat A k‖ ^ 2 := by
    rw [← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro k hk
    have := (Finset.mem_filter.mp hk).2
    have h0 : 0 ≤ τ * p := by positivity
    nlinarith
  have h2 : ∑ k ∈ K, ‖fhat A k‖ ^ 2 ≤ ∑ k : ZMod p, ‖fhat A k‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  rw [sum_fhat_sq] at h2
  have hA := pig_card_le A
  have hpA : (p : ℝ) * A.card ≤ p * p := mul_le_mul_of_nonneg_left hA hp0.le
  have h3 : (K.card : ℝ) * τ ^ 2 ≤ 1 := by
    have : (K.card : ℝ) * τ ^ 2 * p ^ 2 ≤ 1 * p ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have h4 : (K.card : ℝ) < m + 1 := by
    by_contra h
    have h' : (m : ℝ) + 1 ≤ K.card := not_lt.mp h
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg τ)]
  have h5 : (K.card : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; exact h4
  have := Nat.cast_lt.mp h5
  omega

/-! ### The lemmas of §6 -/

/-- Lemma 6.1: if `F(0) = 0` then the zero triples of the shifted unions number at most
`3F(-d) + 3F(-2d) + F(-3d)`. -/
theorem trip_shU_zero (A B C : Finset (ZMod p)) (h0 : trip A B C 0 = 0) (d : ZMod p) :
    trip (shU A d) (shU B d) (shU C d) 0 ≤
      3 * trip A B C (-d) + 3 * trip A B C (-(2 * d)) + trip A B C (-(3 * d)) := by
  classical
  -- the shift attached to a bit: `true` means "in the original set" (shift `0`)
  let s : Bool → ZMod p := fun b => if b then 0 else d
  let G : Bool × Bool × Bool → Finset (ZMod p × ZMod p × ZMod p) := fun b =>
    ((A ×ˢ B ×ˢ C).filter (fun x => x.1 + x.2.1 + x.2.2 = -(s b.1 + s b.2.1 + s b.2.2))).image
      (fun x => (x.1 + s b.1, x.2.1 + s b.2.1, x.2.2 + s b.2.2))
  have hsub : (shU A d ×ˢ shU B d ×ˢ shU C d).filter (fun x => x.1 + x.2.1 + x.2.2 = 0) ⊆
      Finset.univ.biUnion G := by
    intro x hx
    obtain ⟨hmem, hsum⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha, hbc⟩ := Finset.mem_product.mp hmem
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
    refine Finset.mem_biUnion.mpr ⟨(decide (x.1 ∈ A), decide (x.2.1 ∈ B), decide (x.2.2 ∈ C)),
      Finset.mem_univ _, ?_⟩
    have es : ∀ (X : Finset (ZMod p)) (y : ZMod p),
        s (decide (y ∈ X)) = if y ∈ X then 0 else d := by
      intro X y
      by_cases h : y ∈ X <;> simp [s, h]
    refine Finset.mem_image.mpr ⟨(x.1 - s (decide (x.1 ∈ A)), x.2.1 - s (decide (x.2.1 ∈ B)),
      x.2.2 - s (decide (x.2.2 ∈ C))), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [es, es, es]
        exact Finset.mem_product.mpr ⟨pig_shU_sub_mem ha,
          Finset.mem_product.mpr ⟨pig_shU_sub_mem hb, pig_shU_sub_mem hc⟩⟩
      · simp only
        linear_combination hsum
    · simp
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Bool × Bool × Bool))) (t := G)
  have h3 : ∀ b, (G b).card ≤ trip A B C (-(s b.1 + s b.2.1 + s b.2.2)) :=
    fun b => Finset.card_image_le
  have h4 : ∑ b, (G b).card ≤
      ∑ b : Bool × Bool × Bool, trip A B C (-(s b.1 + s b.2.1 + s b.2.2)) :=
    Finset.sum_le_sum fun b _ => h3 b
  have e2 : d + d = 2 * d := by ring
  have e3 : 2 * d + d = 3 * d := by ring
  have h5 : ∑ b : Bool × Bool × Bool, trip A B C (-(s b.1 + s b.2.1 + s b.2.2)) =
      3 * trip A B C (-d) + 3 * trip A B C (-(2 * d)) + trip A B C (-(3 * d)) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, s]
    simp only [ite_true, Bool.false_eq_true, ite_false, add_zero, zero_add, neg_zero, h0, e2, e3]
    ring
  exact (h1.trans (h2.trans h4)).trans_eq h5

/-- Lemmas 6.2 and 6.3 (Fourier pigeonhole): if `F(0) = 0`, `0 < τ ≤ 1`, and `M, m` are
naturals with `τ M ≥ 1`, `τ² (m + 1) > 1` and `M ^ m < p`, then some `d ≠ 0` has
`F(-jd) < 21 τ p²` for `j = 1, 2, 3`. -/
theorem exists_good_shift (A B C : Finset (ZMod p)) (h0 : trip A B C 0 = 0) (τ : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (M m : ℕ) (hM : 1 ≤ τ * M) (hm : 1 < τ ^ 2 * (m + 1))
    (hp : M ^ m < p) :
    ∃ d : ZMod p, d ≠ 0 ∧ (trip A B C (-d) : ℝ) < 21 * τ * (p : ℝ) ^ 2 ∧
      (trip A B C (-(2 * d)) : ℝ) < 21 * τ * (p : ℝ) ^ 2 ∧
      (trip A B C (-(3 * d)) : ℝ) < 21 * τ * (p : ℝ) ^ 2 := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- `1 ≤ τ M ≤ M`
  have hM1R : (1 : ℝ) ≤ M := by nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hM1 : 1 ≤ M := by exact_mod_cast hM1R
  have hMpos : (0 : ℝ) < M := by linarith
  set K := (Finset.univ : Finset (ZMod p)).filter (fun k => τ * p ≤ ‖fhat A k‖) with hK
  have hKcard : K.card ≤ m := pig_large_card A τ hτ0 m hm
  obtain ⟨d, hd0, hd⟩ := pig_pigeonhole K M m hM1 hKcard hp
  have hMτ : 2 * Real.pi / M ≤ 2 * Real.pi * τ := by
    rw [div_le_iff₀ hMpos]
    have := Real.pi_pos
    nlinarith
  have hdK : ∀ k ∈ K, ‖chi k d - 1‖ ≤ 2 * Real.pi * τ :=
    fun k hk => ((hd k hk).trans_le hMτ).le
  have key : ∀ (e : ZMod p) (j : ℝ), 0 ≤ j → j ≤ 3 →
      (∀ k, ‖chi k e - 1‖ ≤ j * ‖chi k d - 1‖) →
      (trip A B C (-e) : ℝ) < 21 * τ * (p : ℝ) ^ 2 := by
    intro e j hj0 hj3 he
    have hb : (trip A B C (-e) : ℝ) ≤ 6 * Real.pi * τ * (p : ℝ) ^ 2 := by
      apply pig_trip_le A B C h0 (-e) (6 * Real.pi * τ)
      intro k
      rw [neg_neg]
      by_cases hk : k ∈ K
      · have h1 : ‖fhat A k‖ ≤ p := (norm_fhat_le A k).trans (pig_card_le A)
        have h2 : ‖chi k e - 1‖ ≤ 6 * Real.pi * τ := by
          calc ‖chi k e - 1‖ ≤ j * ‖chi k d - 1‖ := he k
            _ ≤ 3 * (2 * Real.pi * τ) := mul_le_mul hj3 (hdK k hk) (norm_nonneg _) (by norm_num)
            _ = 6 * Real.pi * τ := by ring
        calc ‖fhat A k‖ * ‖chi k e - 1‖ ≤ p * (6 * Real.pi * τ) :=
              mul_le_mul h1 h2 (norm_nonneg _) hp0.le
          _ = 6 * Real.pi * τ * p := by ring
      · have h1 : ‖fhat A k‖ < τ * p := by
          have : ¬ (τ * p ≤ ‖fhat A k‖) := fun h =>
            hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact not_le.mp this
        have h2 := pig_norm_chi_sub_one_le_two k e
        have hτp : 0 ≤ τ * (p : ℝ) := by positivity
        calc ‖fhat A k‖ * ‖chi k e - 1‖ ≤ (τ * p) * 2 :=
              mul_le_mul h1.le h2 (norm_nonneg _) hτp
          _ ≤ 6 * Real.pi * τ * p := by nlinarith [Real.pi_gt_three]
    have h6 : 6 * Real.pi * τ * (p : ℝ) ^ 2 < 21 * τ * (p : ℝ) ^ 2 := by
      have : 6 * Real.pi < 21 := by linarith [Real.pi_lt_d2]
      have hτp : 0 < τ * (p : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  have e2 : 2 * d = d + d := by ring
  have e3 : 3 * d = d + d + d := by ring
  refine ⟨d, hd0, key d 1 zero_le_one (by norm_num) ?_,
    key (2 * d) 2 zero_le_two (by norm_num) ?_, key (3 * d) 3 (by norm_num) le_rfl ?_⟩
  · intro k; rw [one_mul]
  · intro k
    rw [e2]
    calc ‖chi k (d + d) - 1‖ ≤ ‖chi k d - 1‖ + ‖chi k d - 1‖ := pig_chi_add_sub_one_le k d d
      _ = 2 * ‖chi k d - 1‖ := by ring
  · intro k
    rw [e3]
    calc ‖chi k (d + d + d) - 1‖ ≤ ‖chi k (d + d) - 1‖ + ‖chi k d - 1‖ :=
          pig_chi_add_sub_one_le k _ d
      _ ≤ (‖chi k d - 1‖ + ‖chi k d - 1‖) + ‖chi k d - 1‖ := by
          gcongr; exact pig_chi_add_sub_one_le k d d
      _ = 3 * ‖chi k d - 1‖ := by ring

end LowDensity

#print axioms LowDensity.trip_shU_zero
#print axioms LowDensity.exists_good_shift
