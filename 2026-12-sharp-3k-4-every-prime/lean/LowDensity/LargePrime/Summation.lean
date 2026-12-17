/-
Lemma 4 (summation) of `largeprime/T63-fourier.md`, part (c) with `2κ/R - 1 ≥ 0`.
No extremality: `A, B` are arbitrary nonempty sets in `ZMod p` and `S = A + B`.
Notation: `α = ovl A`, `β = ovl B`, `σ = ovl (A + B)`, `a, b, s` the sizes, `κ = 2ℓ/3`.
-/
import LowDensity.LargePrime.Defs

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- The pointwise inequality behind Lemma 4 on `D = {t ≠ 0 : α(t) + β(t) > 0}`, with
`x = α(t)`, `y = β(t)`, `z = σ(t)`, `κ = 2ℓ/3` and the term `(2κ/R - 1)(x - y)² ≥ 0` dropped:
`σ² + 2σ(α+β) - 6(α²+β²) - 3(α-β)² ≥ κσ + (2κ + 2ℓ)(α+β) + ℓ²/3`.
It is an exact sum of five products of nonnegative factors (`m = max`, `n = min`):
`(z-ℓ-2m)(z+ℓ+2m-κ) + 2(z-ℓ-2m)m + 2(z-ℓ-2n)n + (m-n)(2κ-(m-n)) + 4n(m-n)`. -/
theorem summation_pointwise_mem (x y z ℓ R : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxR : x ≤ R)
    (hyR : y ≤ R) (hℓ : 0 ≤ ℓ) (hκ : 3 * R ≤ 4 * ℓ) (hz : ℓ + 2 * max x y ≤ z) :
    2 * ℓ / 3 * z + 10 * ℓ / 3 * (x + y) + ℓ ^ 2 / 3 ≤
      z ^ 2 + 2 * z * (x + y) - 6 * (x ^ 2 + y ^ 2) - 3 * (x - y) ^ 2 := by
  rcases le_total y x with h | h
  · rw [max_eq_left h] at hz
    have h1 : 0 ≤ z - ℓ - 2 * x := by linarith
    have h2 : 0 ≤ z + ℓ + 2 * x - 2 * ℓ / 3 := by linarith
    have h3 : 0 ≤ z - ℓ - 2 * y := by linarith
    have h4 : 0 ≤ x - y := by linarith
    have h5 : 0 ≤ 4 * ℓ / 3 - x + y := by linarith
    linarith [mul_nonneg h1 h2, mul_nonneg h1 hx, mul_nonneg h3 hy, mul_nonneg h4 h5,
      mul_nonneg hy h4]
  · rw [max_eq_right h] at hz
    have h1 : 0 ≤ z - ℓ - 2 * y := by linarith
    have h2 : 0 ≤ z + ℓ + 2 * y - 2 * ℓ / 3 := by linarith
    have h3 : 0 ≤ z - ℓ - 2 * x := by linarith
    have h4 : 0 ≤ y - x := by linarith
    have h5 : 0 ≤ 4 * ℓ / 3 - y + x := by linarith
    linarith [mul_nonneg h1 h2, mul_nonneg h1 hy, mul_nonneg h3 hx, mul_nonneg h4 h5,
      mul_nonneg hx h4]

-- `hR : 0 < R` is part of the interface of Lemma 4 but is not needed by the proof.
set_option linter.unusedVariables false in
/-- Lemma 4 (c), in the case `3R ≤ 4ℓ` (i.e. `2κ/R ≥ 1`), where the `Δ` term can be dropped. -/
theorem summation_bound (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty)
    (ℓ R W : ℝ) (hℓ : 0 ≤ ℓ) (hR : 0 < R) (hκ : 3 * R ≤ 4 * ℓ)
    (hi : ∀ t : ZMod p, t ≠ 0 → (ovl A t : ℝ) ≤ R ∧ (ovl B t : ℝ) ≤ R)
    (hii : ∀ t : ZMod p, t ≠ 0 → 0 < ovl A t + ovl B t →
      ℓ + 2 * max (ovl A t : ℝ) (ovl B t) ≤ ovl (A + B) t)
    (hiii : (((A + B) - (A + B)).card : ℝ) ≤ 4 * min ((A - A).card : ℝ) ((B - B).card) + W) :
    ((A + B).card : ℝ) ^ 2 - 2 * (A.card : ℝ) ^ 2 - 2 * (B.card : ℝ) ^ 2
      + 2 * ℓ / 3 * (((A + B).card : ℝ) ^ 2 - (A + B).card)
      + 10 * ℓ / 3 * ((A.card : ℝ) ^ 2 - A.card + (B.card : ℝ) ^ 2 - B.card)
      - ℓ ^ 2 / 9 * (3 + W)
      + 2 * ((A + B).card : ℝ) * (A.card + B.card) - 4 * (A.card : ℝ) ^ 2 - 4 * (B.card : ℝ) ^ 2
      - 3 * ((A.card : ℝ) - B.card) ^ 2
    ≤ ∑ t : ZMod p, ((ovl (A + B) t : ℝ) ^ 2 + 2 * ovl (A + B) t * ((ovl A t : ℝ) + ovl B t)
        - 6 * ((ovl A t : ℝ) ^ 2 + (ovl B t : ℝ) ^ 2) - 3 * ((ovl A t : ℝ) - ovl B t) ^ 2) := by
  set S := A + B with hS
  -- `U = (A - A) ∪ (B - B) = D ∪ {0}`
  set U : Finset (ZMod p) := (A - A) ∪ (B - B) with hU
  have hUS : U ⊆ S - S := by
    intro t ht
    obtain ⟨y, hy⟩ := hB
    obtain ⟨x, hx⟩ := hA
    rcases Finset.mem_union.1 ht with h | h
    · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.1 h
      exact Finset.mem_sub.2 ⟨u + y, Finset.add_mem_add hu hy, v + y, Finset.add_mem_add hv hy,
        by ring⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.1 h
      exact Finset.mem_sub.2 ⟨x + u, Finset.add_mem_add hx hu, x + v, Finset.add_mem_add hx hv,
        by ring⟩
  have h0U : (0 : ZMod p) ∈ U := by
    obtain ⟨x, hx⟩ := hA
    exact Finset.mem_union_left _ (Finset.mem_sub.2 ⟨x, hx, x, hx, sub_self x⟩)
  have h0S : (0 : ZMod p) ∈ S - S := hUS h0U
  -- (iii), with `min (|A - A|, |B - B|) ≤ |U|`
  have hcard : ((S - S).card : ℝ) ≤ 4 * (U.card : ℝ) + W := by
    have h1 : ((A - A).card : ℝ) ≤ U.card := by
      exact_mod_cast Finset.card_le_card Finset.subset_union_left
    have h2 := min_le_left ((A - A).card : ℝ) ((B - B).card)
    linarith
  -- the exact value of the summand at `t = 0`, minus the parts accounted for by `g` below
  set K0 : ℝ := ((S.card : ℝ) ^ 2 + 2 * (S.card : ℝ) * ((A.card : ℝ) + B.card)
      - 6 * ((A.card : ℝ) ^ 2 + (B.card : ℝ) ^ 2) - 3 * ((A.card : ℝ) - B.card) ^ 2)
      - 2 * ℓ / 3 * S.card - 10 * ℓ / 3 * ((A.card : ℝ) + B.card) - ℓ ^ 2 / 3 with hK0
  -- the pointwise lower bound: `κσ + (2κ + 2ℓ)(α + β) + ℓ²/3` on `D`, `κσ - ℓ²/9` on
  -- `E' = (S - S) \ U`, `0` outside `S - S`, and the exact value at `t = 0`
  set g : ZMod p → ℝ := fun t =>
      2 * ℓ / 3 * (ovl S t : ℝ) + 10 * ℓ / 3 * ((ovl A t : ℝ) + ovl B t)
      + (if t ∈ U then 4 * ℓ ^ 2 / 9 else 0) - (if t ∈ S - S then ℓ ^ 2 / 9 else 0)
      + (if t = 0 then K0 else 0) with hg
  have hpt : ∀ t : ZMod p, g t ≤ (ovl S t : ℝ) ^ 2 + 2 * ovl S t * ((ovl A t : ℝ) + ovl B t)
        - 6 * ((ovl A t : ℝ) ^ 2 + (ovl B t : ℝ) ^ 2) - 3 * ((ovl A t : ℝ) - ovl B t) ^ 2 := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      simp only [hg, ite_eq_left h0U, ite_eq_left h0S, ite_true, ovl_zero, hK0]
      linarith
    · by_cases htU : t ∈ U
      · -- `t ∈ D`
        have htS := hUS htU
        have hpos : 0 < ovl A t + ovl B t := by
          rcases Finset.mem_union.1 htU with h | h
          · have := (ovl_pos_iff A t).2 h; omega
          · have := (ovl_pos_iff B t).2 h; omega
        have hz := hii t ht0 hpos
        obtain ⟨hxR, hyR⟩ := hi t ht0
        have key := summation_pointwise_mem (ovl A t) (ovl B t) (ovl S t) ℓ R
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hxR hyR hℓ hκ hz
        simp only [hg, ite_eq_left htU, ite_eq_left htS, ite_eq_right ht0]
        linarith
      · have hA0 : ovl A t = 0 := by
          by_contra h
          exact htU (Finset.mem_union_left _ ((ovl_pos_iff A t).1 (Nat.pos_of_ne_zero h)))
        have hB0 : ovl B t = 0 := by
          by_contra h
          exact htU (Finset.mem_union_right _ ((ovl_pos_iff B t).1 (Nat.pos_of_ne_zero h)))
        by_cases htS : t ∈ S - S
        · -- `t ∈ E'`: `σ² - κσ ≥ -κ²/4 = -ℓ²/9`
          simp only [hg, ite_eq_right htU, ite_eq_left htS, ite_eq_right ht0, hA0, hB0,
            Nat.cast_zero]
          linarith [sq_nonneg ((ovl S t : ℝ) - ℓ / 3)]
        · have hS0 : ovl S t = 0 := by
            by_contra h
            exact htS ((ovl_pos_iff S t).1 (Nat.pos_of_ne_zero h))
          simp only [hg, ite_eq_right htU, ite_eq_right htS, ite_eq_right ht0, hA0, hB0, hS0,
            Nat.cast_zero]
          norm_num
  have hsum : ∑ t, g t = 2 * ℓ / 3 * (S.card : ℝ) ^ 2
      + 10 * ℓ / 3 * ((A.card : ℝ) ^ 2 + (B.card : ℝ) ^ 2)
      + 4 * ℓ ^ 2 / 9 * U.card - ℓ ^ 2 / 9 * (S - S).card + K0 := by
    have eS : ∑ t, (ovl S t : ℝ) = (S.card : ℝ) ^ 2 := by exact_mod_cast sum_ovl S
    have eA : ∑ t, (ovl A t : ℝ) = (A.card : ℝ) ^ 2 := by exact_mod_cast sum_ovl A
    have eB : ∑ t, (ovl B t : ℝ) = (B.card : ℝ) ^ 2 := by exact_mod_cast sum_ovl B
    have eU : ∑ t : ZMod p, (if t ∈ U then (4 * ℓ ^ 2 / 9 : ℝ) else 0)
        = 4 * ℓ ^ 2 / 9 * U.card := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have eSS : ∑ t : ZMod p, (if t ∈ S - S then (ℓ ^ 2 / 9 : ℝ) else 0)
        = ℓ ^ 2 / 9 * (S - S).card := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have e0 : ∑ t : ZMod p, (if t = 0 then K0 else 0) = K0 := by
      simp
    simp only [hg, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, eS, eA, eB,
      eU, eSS, e0]
  have hmono := Finset.sum_le_sum (fun t (_ : t ∈ (Finset.univ : Finset (ZMod p))) => hpt t)
  rw [hsum] at hmono
  -- the terms in `|U| = |D| + 1` cancel exactly (this is where `κ = 2ℓ/3` is used)
  have hW := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ ℓ ^ 2 / 9)
  rw [hK0] at hmono
  linarith

end LowDensity

#print axioms LowDensity.summation_bound
