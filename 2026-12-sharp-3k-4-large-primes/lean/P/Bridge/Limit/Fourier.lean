import P.Bridge.LimitStatements

/-!
# Block `Limit`: Fourier facts on `ℤ/p` (copied from lowdensity)

Proofs copied from lowdensity `LowDensity/LargePrime/Pigeon.lean` (`pig_trip_eq`,
`pig_trip_norm`, `pig_trip_le`, `trip_shU_zero`) and `Spectral.lean` (`chi_add`, `norm_chi`), on the
same definitions (`Defs.lean` Part 1 is a verbatim copy). Names carry the prefix `lim_` so that they do
not clash with the names in the low-density library. Parseval (`lim_sum_fhat_sq`) is proved here directly
from orthogonality.
-/

open Finset
open scoped Pointwise

namespace BridgePlan

open LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem lim_chi_add (k x y : ZMod p) : chi k (x + y) = chi k x * chi k y := by
  unfold chi; rw [mul_add, AddChar.map_add_eq_mul]

theorem lim_norm_chi (k x : ZMod p) : ‖chi k x‖ = 1 := by
  unfold chi; exact AddChar.norm_apply _ _

theorem lim_chi_zero (k : ZMod p) : chi k 0 = 1 := by
  unfold chi; rw [mul_zero, AddChar.map_zero_eq_one]

theorem lim_sum_chi_eq (u : ZMod p) :
    ∑ k : ZMod p, chi k u = if u = 0 then (p : ℂ) else 0 := by
  unfold chi
  have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p)) u (ZMod.isPrimitive_stdAddChar p)
  rw [this, ZMod.card]
  split_ifs <;> simp

/-- Parseval: `∑_k |X̂(k)|² = p |X|`. -/
theorem lim_sum_fhat_sq (X : Finset (ZMod p)) :
    ∑ k : ZMod p, ‖fhat X k‖ ^ 2 = (p : ℝ) * X.card := by
  classical
  have h : ∀ k : ZMod p, ((‖fhat X k‖ ^ 2 : ℝ) : ℂ) = ∑ x ∈ X, ∑ y ∈ X, chi k (x - y) := by
    intro k
    rw [Complex.ofReal_pow, ← Complex.mul_conj', fhat, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg, lim_chi_add]
    congr 1
    unfold chi
    rw [mul_neg, AddChar.map_neg_eq_conj]
  have h2 : ((∑ k : ZMod p, ‖fhat X k‖ ^ 2 : ℝ) : ℂ) = (((p : ℝ) * X.card : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [h]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (ZMod p))), lim_sum_chi_eq, sub_eq_zero]
    simp only [Finset.sum_ite_eq]
    simp [mul_comm]
  exact_mod_cast h2

/-- Fourier inversion for the triple count: `p F(t) = ∑_k Â(k) B̂(k) Ĉ(k) e(-kt/p)`. -/
theorem lim_trip_eq (A B C : Finset (ZMod p)) (t : ZMod p) :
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
    rw [sub_eq_add_neg, lim_chi_add, lim_chi_add, lim_chi_add]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [lim_sum_chi_eq, sub_eq_zero]
  unfold trip
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- `p F(t) ≤ ∑_k |Â(k)| |e(-kt/p) - 1| |B̂(k)| |Ĉ(k)|` when `F(0) = 0`. -/
theorem lim_trip_norm (A B C : Finset (ZMod p)) (h0 : trip A B C 0 = 0) (t : ZMod p) :
    (p : ℝ) * (trip A B C t : ℝ) ≤
      ∑ k : ZMod p, ‖fhat A k‖ * ‖chi k (-t) - 1‖ * (‖fhat B k‖ * ‖fhat C k‖) := by
  have h1 := lim_trip_eq A B C t
  have h2 := lim_trip_eq A B C 0
  rw [h0, Nat.cast_zero, mul_zero, neg_zero] at h2
  have h3 : (p : ℂ) * (trip A B C t : ℂ) =
      ∑ k : ZMod p, fhat A k * fhat B k * fhat C k * (chi k (-t) - 1) := by
    rw [h1]
    have : ∑ k : ZMod p, fhat A k * fhat B k * fhat C k * (chi k (-t) - 1) =
        ∑ k : ZMod p, fhat A k * fhat B k * fhat C k * chi k (-t) -
          ∑ k : ZMod p, fhat A k * fhat B k * fhat C k * chi k 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lim_chi_zero]; ring
    rw [this, ← h2, sub_zero]
  have h4 : (p : ℝ) * (trip A B C t : ℝ) = ‖(p : ℂ) * (trip A B C t : ℂ)‖ := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  rw [h4, h3]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_mul, norm_mul, norm_mul]; ring

/-- `|X| ≤ p` for `X ⊆ ℤ/p`. -/
theorem lim_card_le (X : Finset (ZMod p)) : (X.card : ℝ) ≤ p := by
  have := (Finset.card_le_univ X).trans (ZMod.card p).le
  exact_mod_cast this

/-- If `|Â(k)| |e(-kt/p) - 1| ≤ c p` for all `k` and `F(0) = 0`, then `F(t) ≤ c p²`. -/
theorem lim_trip_le (A B C : Finset (ZMod p)) (h0 : trip A B C 0 = 0) (t : ZMod p) (c : ℝ)
    (hk : ∀ k : ZMod p, ‖fhat A k‖ * ‖chi k (-t) - 1‖ ≤ c * p) :
    (trip A B C t : ℝ) ≤ c * (p : ℝ) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := lim_trip_norm A B C h0 t
  have hB := lim_card_le B
  have hC := lim_card_le C
  have hBC : ∑ k : ZMod p, ‖fhat B k‖ * ‖fhat C k‖ ≤ (p : ℝ) ^ 2 := by
    have : ∀ k : ZMod p, ‖fhat B k‖ * ‖fhat C k‖ ≤ (‖fhat B k‖ ^ 2 + ‖fhat C k‖ ^ 2) / 2 := by
      intro k; nlinarith [sq_nonneg (‖fhat B k‖ - ‖fhat C k‖)]
    calc ∑ k : ZMod p, ‖fhat B k‖ * ‖fhat C k‖
        ≤ ∑ k : ZMod p, (‖fhat B k‖ ^ 2 + ‖fhat C k‖ ^ 2) / 2 :=
          Finset.sum_le_sum fun k _ => this k
      _ = ((p : ℝ) * B.card + p * C.card) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, lim_sum_fhat_sq, lim_sum_fhat_sq]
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


/-- `X ∪ (X + d)`. -/
def limShU (X : Finset (ZMod p)) (d : ZMod p) : Finset (ZMod p) := X ∪ X.image (fun x => x + d)

/-- A point of `X ∪ (X + d)` minus its shift (`0` if it lies in `X`, else `d`) lies in `X`. -/
theorem lim_limShU_sub_mem {X : Finset (ZMod p)} {d x : ZMod p} (hx : x ∈ limShU X d) :
    x - (if x ∈ X then 0 else d) ∈ X := by
  by_cases h : x ∈ X
  · simp [h]
  · simp only [h, ite_false]
    unfold limShU at hx
    rcases Finset.mem_union.mp hx with h' | h'
    · exact absurd h' h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h'
      simpa using hy


/-- Zero triples of the shifted unions are at most `3F(-d) + 3F(-2d) + F(-3d)`. -/
theorem lim_trip_shU_zero (A B C : Finset (ZMod p)) (h0 : trip A B C 0 = 0) (d : ZMod p) :
    trip (limShU A d) (limShU B d) (limShU C d) 0 ≤
      3 * trip A B C (-d) + 3 * trip A B C (-(2 * d)) + trip A B C (-(3 * d)) := by
  classical
  -- the shift attached to a bit: `true` means "in the original set" (shift `0`)
  let s : Bool → ZMod p := fun b => if b then 0 else d
  let G : Bool × Bool × Bool → Finset (ZMod p × ZMod p × ZMod p) := fun b =>
    ((A ×ˢ B ×ˢ C).filter (fun x => x.1 + x.2.1 + x.2.2 = -(s b.1 + s b.2.1 + s b.2.2))).image
      (fun x => (x.1 + s b.1, x.2.1 + s b.2.1, x.2.2 + s b.2.2))
  have hsub : (limShU A d ×ˢ limShU B d ×ˢ limShU C d).filter (fun x => x.1 + x.2.1 + x.2.2 = 0) ⊆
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
        exact Finset.mem_product.mpr ⟨lim_limShU_sub_mem ha,
          Finset.mem_product.mpr ⟨lim_limShU_sub_mem hb, lim_limShU_sub_mem hc⟩⟩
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

end BridgePlan
